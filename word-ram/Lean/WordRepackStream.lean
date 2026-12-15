import WordRepackTable
/-! Stream the live selector labels from an ordinary [IX7, IX8)
array. The selector phase borrows the expired virtual-alias metadata,
not a field word or an addressed cell from the old Gram bank. -/
namespace WordRAM.Native.Repack
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC leAt jumpAt)
open WordBootGate (save sameEnv captureAt captured ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootCursor (addAt bump bump_read bump_other)
set_option maxHeartbeats 2300000
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {σ τ ω : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def stream (σ : State b f) (j : Nat) :=
  labelAt σ (.reg (labelAt σ (.reg 7)+j))

structure Slice (σ : State b f) (n m : Nat) : Prop where
  scratch : Small b 8
  lo : 8<labelAt σ (.reg 7)
  length : labelAt σ (.reg 8)=labelAt σ (.reg 7)+n
  legal : ∀j<n,stream σ j<m

structure Cursor (σ τ : State b f) (i : Nat) : Prop where
  data : τ.data=σ.data
  out : τ.out=σ.out
  next : labelAt τ (.reg 7)=labelAt σ (.reg 7)+i
  stable : ∀j, Small b j → j≠7 → labelAt τ (.reg j)=labelAt σ (.reg j)

theorem Slice.room (a : Slice σ n m) : Small b (labelAt σ (.reg 7)+n) := by
  rw [←a.length];exact (σ.ix _).isLt

theorem Cursor.source (u : Cursor σ τ i) (a : Slice σ n m) (lt : i<n) :
    labelAt τ (.ptr 7)=stream σ i := by
  have eq : labelAt τ (.ptr 7)=labelAt τ (.reg (labelAt τ (.reg 7))) := by
    have low : idx b (τ.ix (idx b 7)).val = τ.ix (idx b 7) := Fin.ext (idx_eq (τ.ix _).isLt)
    simp only [labelAt,socket,low]
  rw [eq,u.next];exact u.stable _ (a.room.down (by omega)) (by have := a.lo;omega)

theorem Cursor.step (u : Cursor σ τ i) (a : Slice σ n m) (lt : i<n) :
    Cursor σ (bump τ 7) (i+1) := by
  have e : Small b (labelAt τ (.reg 7)+1) := by rw [u.next];exact a.room.down (by omega)
  exact ⟨u.data,u.out,by rw [bump_read τ 7 e,u.next,Nat.add_assoc],
    fun j sj ne=>(bump_other _ (a.scratch.down (by decide)) sj ne).trans (u.stable _ sj ne)⟩

def saveAt := Cmd.store .label .zero (.reg .old) .zero (.reg .hit)
def streamCode (p : Nat) : List Code :=
  [.ordinary (.le (.reg 8) (.reg 7) (p+7)),.capture .hit (.ptr 7),
   .execute false saveAt,.execute true saveAt,
   .compute false .old (.add (.reg .old) (.reg .seen)),
   .ordinary (.inc (.reg 7) (.reg 7)),.ordinary (.jump p)]

structure Frame (h g : Mem b) : Prop where
  keep : g .gram=h .gram
  data : g .digit=h .digit
  rest : ∀j k, Small b k → k≠0 → get g .label 0 j k=get h .label 0 j k

theorem Frame.id (h : Mem b) : Frame h h := ⟨rfl,rfl,fun _ _ _ _=>rfl⟩
theorem Frame.insert (u : Frame h g) (i k : Nat) :
    Frame h (put g .label 0 i 0 k) := by
  refine ⟨u.keep,u.data,?_⟩
  intro j l sz ne
  rw [←u.rest _ _ sz ne];simp [get,put,idx_eq sz,ne]

theorem Readout.insert (p : Readout S g i m) (small : Small b i) (size : Small b m)
    (ok : S i<m) : Readout S (put g .label 0 i 0 (S i)) (i+1) m := by
  have fit := nat_fits (size.down (Nat.le_of_lt ok))
  constructor
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [read_put _ _ _ small_zero (small.down (Nat.le_of_lt lt)) small_zero _ _ _ fit,ite_eq_right (by omega)]
      exact p.atSlot j lt
    exact written small_zero small small_zero fit
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact p.bounds _ lt
  exact ok

structure Written (σ τ : State b f) (H D : File b) (V : Store) (M : Nat→Int)
    (i m r w K : Nat) : Prop where
  cursor : Cursor σ τ i
  old : TripleTable D V M m r w K
  main : Readout (stream σ) D.main i m
  aux : Readout (stream σ) D.aux i m
  src : Frame H.main D.main
  sec : Frame H.aux D.aux
  seen : atReg D.env .seen 1
  index : atReg D.env .old i

theorem boundary (front tail : List Code) (pc : Small b (front.length+6))
    (a : Slice σ n m) (p : Cursor σ τ i) :
    Tick C I (front++streamCode front.length++tail) (atPC τ D front.length)
      (.step (atPC τ D (if n≤i then front.length+7 else front.length+1))) 1 := by
  have t := leAt (C:=C) (I:=I) (σ:=τ) (H:=D) (a:=8) (c:=7) (dest:=front.length+7)
    (pc.down (show front.length+0≤front.length+6 by omega))
    (WordBootCell.embedded front (streamCode front.length) tail 0 (show 0<7 by decide))
  rw [p.next,p.stable 8 a.scratch (by decide),a.length] at t
  simp only [Nat.add_le_add_iff_left] at t
  exact t

theorem lap (front tail : List Code) (pc : Small b (front.length+6))
    (a : Slice σ n m) (p : Written σ τ H D V M i m r w K) (lt : i<n) (small : Small b m) :
    ∃E,Run C I (front++streamCode front.length++tail) (atPC τ D front.length)
      (.step (atPC (bump τ 7) E front.length)) 23 ∧
      Written σ (bump τ 7) H E V M (i+1) m r w K := by
  let j := stream σ i
  let A := save D .hit j
  let B := A.save false (put A.main .label 0 i 0 j)
  let G := B.save true (put B.aux .label 0 i 0 j)
  let E := save G .old (i+1:Nat)
  have ent (k : Nat) (hk : k<7) := WordBootCell.embedded front (streamCode front.length) tail k hk
  have ok (k : Nat) (hk : k<7) := pc.down (show front.length+k≤front.length+6 by omega)
  have t0 := boundary (C:=C) (I:=I) (D:=D) front tail pc a p.cursor
  rw [ite_eq_right (Nat.not_le_of_lt lt)] at t0
  have t1 := captureAt (C:=C) (I:=I) (σ:=τ) (H:=D) (dst:=.hit) (a:=.ptr 7)
    (ok 1 (by decide)) (ent 1 (by decide))
  rw [p.cursor.source a lt] at t1
  have si : Small b (i+1) := a.room.down (by omega)
  have sj : Small b j := small.down (Nat.le_of_lt (a.legal i lt))
  have addr : atReg A.env .old i := p.index
  have key : atReg A.env .hit j := ownEnv D .hit (nat_fits sj)
  have e (h : Mem b) : Exec h A.env saveAt (put h .label 0 i 0 j) 5 :=
    .store zero_read (var_read addr) zero_read (var_read key)
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=τ) (H:=A) (l:=false) (c:=saveAt)
    (ok 2 (by decide)) (ent 2 (by decide)) (e A.main)
  have t3 := Launch.executeAt (C:=C) (I:=I) (σ:=τ) (H:=B) (l:=true) (c:=saveAt)
    (ok 3 (by decide)) (ent 3 (by decide)) (e B.aux)
  have inc : Eval G.main G.env (.add (.reg .old) (.reg .seen)) (i+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read addr) (var_read (show atReg A.env .seen 1 from p.seen)) (si.down (by omega))
  have t4 := compAt (C:=C) (I:=I) (σ:=τ) (H:=G) (r:=.old)
    (ok 4 (by decide)) (ent 4 (by decide)) inc (nat_fits si)
  have t5 := addAt (C:=C) (I:=I) (σ:=τ) (H:=E) (r:=7)
    (ok 5 (by decide)) (ent 5 (by decide))
  have t6 := jumpAt (C:=C) (I:=I) (σ:=bump τ 7) (H:=E) (dest:=front.length)
    pc (ent 6 (by decide))
  exact ⟨E,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))),
    p.cursor.step a lt,⟨p.old.br,p.old.bw,⟨fun a b c d e f=>p.old.aux.digits a b c d e f,fun a b c d e f=>p.old.aux.matrix a b c d e f⟩,fun i h=>p.old.main i h,p.old.norm,p.old.size⟩,
    p.main.insert p.index.small small (a.legal _ lt),p.aux.insert p.index.small small (a.legal _ lt),
    p.src.insert i j,p.sec.insert i j,p.seen,ownEnv G .old (nat_fits si)⟩

theorem walk (front tail : List Code) (pc : Small b (front.length+6))
    (a : Slice σ n m) (p : Written σ τ H D V M i m r w K) (small : Small b m)
    (left : Nat) (eq : i+left=n) :
    ∃ω E,Run C I (front++streamCode front.length++tail) (atPC τ D front.length)
      (.step (atPC ω E (front.length+7))) (23*left+1) ∧
      Written σ ω H E V M n m r w K := by
  induction left generalizing i D τ with
  | zero =>
    have lt := boundary (C:=C) (I:=I) (D:=D) front tail pc a p.cursor
    rw [ite_eq_left (show n≤i by omega)] at lt
    exact ⟨τ,D,.one lt,by rw [←eq];exact p⟩
  | succ left ih =>
    obtain ⟨E,t,k⟩ := lap (C:=C) (I:=I) front tail pc a p (by omega) small
    obtain ⟨ω,J,v,d⟩ := ih k (by omega)
    rw [Nat.mul_succ,show 23*left+23+1=23+(23*left+1) by omega]
    exact ⟨ω,J,t.append v,d⟩


def beginCode : List Code := [.lit .old 0,.lit .seen 1]
def endCode : List Code := [.compute false .labels (.reg .old),.execute false gatherMain,.execute true gatherAux]
def repack (p : Nat) := beginCode++streamCode (p+2)++endCode
theorem length (p : Nat) : (repack p).length=12 := rfl

theorem beginAt (front tail : List Code) (pc : Small b (front.length+1))
    (p : TripleTable H V M m r w K) (one : Small b 1) :
    ∃D,Run C I (front++beginCode++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+2))) 2 ∧ Written σ σ H D V M 0 m r w K := by
  let A := save H .old 0
  let D := save A .seen 1
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old)
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front beginCode tail 0 (by decide)) fits_zero
  have unit : Fits b 1 := one
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    pc (WordBootCell.embedded front beginCode tail 1 (by decide)) unit
  exact ⟨D,.more t0 (.one t1),⟨rfl,rfl,rfl,fun _ _ _=>rfl⟩,
    ⟨p.br,p.bw,p.aux,p.main,p.norm,p.size⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩,
    Frame.id _,Frame.id _,decode unit,decode fits_zero⟩

def Other (h g : Mem b) := ∀j k, Small b k → k≠0 → get g .label 0 j k=get h .label 0 j k

theorem endAt (front tail : List Code) (pc : Small b (front.length+2))
    (p : Written σ τ H D V M n m r w K) (sm : Small b m) (sr : Small b (2*r)) (two : Small b 2) :
    ∃B,Run C I (front++endCode++tail) (atPC τ D front.length)
      (.step (atPC τ B (front.length+3))) (5+totalCharge r n w) ∧
      TripleTable B (V ∘ stream σ) (M ∘ stream σ) n r w K ∧
      atReg B.env .labels n ∧ B.main .gram=H.main .gram ∧ Other H.main B.main ∧ Other H.aux B.aux := by
  let E := save D .labels n
  have ent (j : Nat) (hj : j<3) := WordBootCell.embedded front endCode tail j hj
  have ok (j : Nat) (hj : j<3) := pc.down (show front.length+j≤front.length+2 by omega)
  have t0 := compAt (C:=C) (I:=I) (σ:=τ) (H:=D) (r:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) (var_read p.index) p.index.fit
  have tab : TripleTable E V M m r w K :=
    ⟨p.old.br,p.old.bw,p.old.aux,p.old.main,p.old.norm,p.old.size⟩
  have q : atReg E.env .labels n := ownEnv D .labels p.index.fit
  obtain ⟨a,d,e,u,z,v⟩ := materialize tab p.main p.aux sm q sr p.seen two
  have t1 := Launch.executeAt (C:=C) (I:=I) (σ:=τ) (H:=E) (l:=false) (c:=gatherMain)
    (ok 1 (by decide)) (ent 1 (by decide)) e
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=τ) (H:=E.save false a) (l:=true) (c:=gatherAux)
    pc (ent 2 (by decide)) u
  rw [show 5+totalCharge r n w=3+(charge false 1 n 1+1+
    (charge false r n w+charge true r n n+1)) by unfold totalCharge;omega]
  refine ⟨_,.more t0 (.more t1 (.one t2)),z,q,v.keep.trans p.src.keep,?_,?_⟩
  · intro i j sj nz
    change get a .label 0 i j=_
    have eq : a .label=D.main .label := v.main
    unfold get;rw [eq];exact p.src.rest _ _ sj nz
  intro i j sj nz
  change get d .label 0 i j=_
  have eq : d .label=D.aux .label := v.aux
  unfold get;rw [eq];exact p.sec.rest _ _ sj nz

theorem compact (front tail : List Code) (pc : Small b (front.length+11))
    (a : Slice σ n m) (tab : TripleTable H V M m r w K) (sm : Small b m) (sr : Small b (2*r)) :
    ∃τ B,Run C I (front++repack front.length++tail) (atPC σ H front.length)
      (.step (atPC τ B (front.length+12))) (46+66*n+r*(28+n*(28+29*w+32*n))) ∧
      Cursor σ τ n ∧ TripleTable B (V ∘ stream σ) (M ∘ stream σ) n r w K ∧
      atReg B.env .labels n ∧ B.main .gram=H.main .gram ∧ Other H.main B.main ∧ Other H.aux B.aux := by
  let Q := streamCode (front.length+2)
  have len : (front++beginCode).length=front.length+2 := by rw [List.length_append];rfl
  have mid : (front++beginCode++Q).length=front.length+9 := by rw [List.length_append,len];rfl
  obtain ⟨A,t0,pre⟩ := beginAt (C:=C) (I:=I) (σ:=σ)
    front (Q++endCode++tail) (pc.down (by omega)) tab (a.scratch.down (by decide))
  obtain ⟨τ,D,t1,p⟩ := walk (C:=C) (I:=I) (front++beginCode) (endCode++tail)
    (pc.down (by omega)) a pre sm n (Nat.zero_add _)
  obtain ⟨B,t2,post⟩ := endAt (C:=C) (I:=I) (front++beginCode++Q) tail
    (pc.down (by rw [mid])) p sm sr (a.scratch.down (by decide))
  rw [len] at t1
  rw [mid] at t2
  have e : 46+66*n+r*(28+n*(28+29*w+32*n))=2+((23*n+1)+(5+totalCharge r n w)) := by
    have := price r n w;unfold bill at this;omega
  rw [e]
  simp only [repack,Q,List.append_assoc] at t0 t1 t2 ⊢
  exact ⟨τ,B,t0.append (t1.append t2),p.cursor,post⟩

#print axioms compact

end WordRAM.Native.Repack
