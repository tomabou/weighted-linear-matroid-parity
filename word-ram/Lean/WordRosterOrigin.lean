import WordRosterRegenerate

namespace WordRAM.Native.Repack.Active
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle
open PortController (span grand)
open WordOrbit.Packed (previous priorAxis)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {u : Input F P} {sc : Scalars P} {A : Harvest F P} {routes : Nat→List Nat}


open WordBootGate (captureAt)

def carryO : List Code :=
  [.capture .hit (.reg 23),.execute false saveAt,.execute true saveAt,
   .compute false .terms (.reg .old),.compute false .old (.add (.reg .old) (.reg .labels))]

def extension (S : Nat→Nat) (i j : Nat) := fun k=>if k=i then j else S k

theorem extendLast (p : Readout S h i m) (small : Small b i) (size : Small b m)
    (ok : j<m) : Readout (extension S i j) (put h .label 0 i 0 j) (i+1) m :=by
  have y : Readout (extension S i j) h i m:=by
    constructor
    · intro k hk; simp [extension,show k≠i by omega,p.atSlot _ hk]
    intro k hk; simpa [extension,show k≠i by omega] using p.bounds k hk
  simpa [extension] using y.insert small size (by simpa [extension] using ok)

theorem moreO (front tail : List Code) (pc : Small b (front.length+4))
    (p : StateAt S H D V M i n m r w K) (small : Small b m) (si : Small b (i+1))
    (read : labelAt σ (.reg 23)=j) (lt : j<m) :
    ∃E,Run C I (front++carryO++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+5))) 23 ∧
      StateAt (extension S i j) H E V M (i+1) i m r w K := by
  let A := save D .hit j
  let B := A.save false (put A.main .label 0 i 0 j)
  let G := B.save true (put B.aux .label 0 i 0 j)
  let Y := save G .terms i
  let E := save Y .old (i+1:Nat)
  have ent (k : Nat) (hk : k<5) := WordBootCell.embedded front carryO tail k hk
  have ok (k : Nat) (hk : k<5) := pc.down (show front.length+k≤front.length+4 by omega)
  have t1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.hit) (a:=.reg 23)
    (ok 0 (by decide)) (ent 0 (by decide))
  rw [read] at t1
  have sj : Small b j := small.down (Nat.le_of_lt lt)
  have addr : atReg A.env .old i := p.index
  have key : atReg A.env .hit j := ownEnv D .hit (nat_fits sj)
  have e (h : Mem b) : Exec h A.env saveAt (put h .label 0 i 0 j) 5 :=
    .store zero_read (var_read addr) zero_read (var_read key)
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=A) (l:=false) (c:=saveAt)
    (ok 1 (by decide)) (ent 1 (by decide)) (e A.main)
  have t3 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=true) (c:=saveAt)
    (ok 2 (by decide)) (ent 2 (by decide)) (e B.aux)

  have t4 := compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.terms)
    (ok 3 (by decide)) (ent 3 (by decide)) (var_read addr) addr.fit
  have inc : Eval Y.main Y.env (.add (.reg .old) (.reg .labels)) (i+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg Y.env .old i from addr)) (var_read (show atReg Y.env .labels 1 from p.fixed.one)) (si.down (by omega))
  have t5 := compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.old)
    pc (ent 4 (by decide)) inc (nat_fits si)
  exact ⟨E,.more t1 (.more t2 (.more t3 (.more t4 (.one t5)))),
    ⟨p.old.br,p.old.bw,⟨fun a b c d e f=>p.old.aux.digits a b c d e f,
      fun a b c d e f=>p.old.aux.matrix a b c d e f⟩,fun i h=>p.old.main i h,p.old.norm,p.old.size⟩,
    extendLast p.main p.index.small small lt,extendLast p.aux p.index.small small lt,
    p.src.insert i j,p.sec.insert i j,⟨p.fixed.one,p.fixed.neg,p.fixed.space⟩,p.seen,
    ownEnv G .terms addr.fit,ownEnv Y .old (nat_fits si)⟩

def refreshO (p : Nat):=beginCode++loop (p+2)++carryO++endCode
theorem slotsO (p : Nat) : (refreshO p).length=16 := rfl

theorem runO (front tail : List Code) (pc : Small b (front.length+15))
    (a : Reads H.main S n m) (tab : TripleTable H V M m r w K) (sm : Small b m) (sr : Small b (2*r))
    (fixed : Low32.Const H.env) (lenN : atReg H.env .terms n) (room : Small b (n+2))
    (read : labelAt σ (.reg 23)=j) (lt : j<m) :
    let Q:=extension S (n+1) j
    ∃B q,Run C I (front++refreshO front.length++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+16))) q ∧ q ≤ fee r (n+2) w ∧
      TripleTable B (V ∘ Q) (M ∘ Q) (n+2) r w K ∧
      atReg B.env .labels (n+2) ∧ B.main .gram=H.main .gram := by
  let Q := loop (front.length+2)
  have len : (front++beginCode).length=front.length+2 := by rw [List.length_append];rfl
  have mid : (front++beginCode++Q).length=front.length+8 := by rw [List.length_append,len];rfl
  have last : (front++beginCode++Q++carryO).length=front.length+13 := by rw [List.length_append,mid];rfl
  obtain ⟨A,t0,pre⟩ := beginAt (C:=C) (I:=I) (σ:=σ) (S:=S)
    front (Q++carryO++endCode++tail) (pc.down (by omega)) tab fixed lenN
  obtain ⟨D,q,t1,bq,p⟩ := walk (C:=C) (I:=I) (σ:=σ) (front++beginCode) (carryO++endCode++tail)
    (pc.down (by omega)) a pre sm (room.down (by omega)) (n+1) (Nat.zero_add _)
  obtain ⟨Y,t2,v⟩:=moreO (C:=C) (I:=I) (front++beginCode++Q) (endCode++tail)
    (pc.down (by omega)) p sm room read lt
  obtain ⟨B,t3,k,l,z,_⟩ := endAt (C:=C) (I:=I) (σ:=σ) (front++beginCode++Q++carryO) tail
    (pc.down (by omega)) v sm sr (fixed.space.down (by decide))
  rw [len] at t1
  rw [mid] at t2
  rw [last] at t3
  simp only [refreshO,Q,List.append_assoc] at t0 t1 t2 t3 ⊢
  refine ⟨B,_,t0.append (t1.append (t2.append t3)),?_,k,l,z⟩
  have v0 := price r (n+2) w; unfold bill at v0;unfold fee; rw [show n+1+1=n+2 by omega];omega

#print axioms runO
end WordRAM.Native.Repack.Active

