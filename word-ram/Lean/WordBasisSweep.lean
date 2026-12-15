import WordBasisFeed
import WordLinearUpdate
import WordBasisTrack
namespace WordRAM.Native.Birth
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before)
open WordRAM.Native.Dynamic (text)
open WordBootAuxCPU (atPC)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l B : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def body := text feed 2 1
def loop (p : Nat) : List Code := [.branch guard (.reg .labels) (p+42)]++body++again p
theorem length (p : Nat) : (loop p).length=42 := rfl

structure Built (J : Job F P) (L : Nat→Int) (H : File b) (r w s K i : Nat) (M : Nat→Int) (V : Store) : Prop where
  table : TripleTable H V M (s+grand J.u+i) r w K
  supply : Supports M V (grand J.u) s (s+grand J.u+i) w (Launch.ext J.u L)
  ready : Live H (grand J.u) s i
  rows : ∀ j<i,M (s+grand J.u+j)=scalar J L j ∧
    V (s+grand J.u+j)=decodeAt (grand J.u) w (result J j)

theorem advanceAt (front tail : List Code) (pc : Small b (front.length+34))
    (h : Built J L H r w s K i M V) (ok : i<span J.u) (p : Metadata J H.main)
    (caps : ∀j,(Launch.ext J.u L j).natAbs≤B) (cap : 3*B≤K)
    (safe : Linear.RoomFor b 7 4 K w 2 1) :
    ∃D q,Run C I (front++body++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+35))) q ∧
      q≤2101+Dynamic.fee r w (s+grand J.u+i) 7 ∧
      TripleTable D (putAt V (s+grand J.u+i) (decodeAt (grand J.u) w (result J i)))
        (putAt M (s+grand J.u+i) (scalar J L i)) (s+grand J.u+i+1) r w K ∧
      D.main .gram=H.main .gram ∧ atReg D.env .scale 1 ∧ Track D (grand J.u) s i := by
  have a := h.ready
  have rule := model caps cap h.supply ok
  have arg := compile p a.fixed a.num a.shift a.ix ok (a.next.small.down (Nat.le_add_right _ _))
  obtain ⟨D,q,path,fee,tab,eq,one,env⟩ := Dynamic.update (C:=C) (I:=I) (σ:=σ)
    front tail (es:=feed) (pc.down (by change front.length+4*7+6≤front.length+34;omega)) h.table rule safe
    a.next a.blk a.dig a.fixed (Nat.le_refl 7) arg
  refine ⟨D,q,path,fee,tab,eq,one,?_,?_,?_,?_,?_,?_⟩
  · exact (env .inner (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.grand
  · exact (env .outer (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.shift
  · exact (env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.next
  · exact (env .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.ix
  · exact (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.blk
  exact (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.dig

def rate (r w s n : Nat) := 2129+Dynamic.fee r w (s+n+2*n) 7
theorem mono (r w s n : Nat) (le : i≤2*n) :
    2129+Dynamic.fee r w (s+n+i) 7 ≤ rate r w s n := by
  unfold rate Dynamic.fee insertCost layerCost offFee
  refine Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
      (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul (by omega) (Nat.le_refl _))) (Nat.le_refl _))) (Nat.le_refl _)))))

theorem lap (front tail : List Code) (pc : Small b (front.length+41))
    (h : Built J L H r w s K i M V) (ok : i<span J.u) (p : Metadata J H.main)
    (caps : ∀j,(Launch.ext J.u L j).natAbs≤B) (cap : 3*B≤K)
    (safe : Linear.RoomFor b 7 4 K w 2 1) (room : Small b (s+grand J.u+2*grand J.u+1)) :
    ∃D q M' V',Run C I (front++loop front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D front.length)) q ∧ q≤rate r w s (grand J.u) ∧
      Built J L D r w s K (i+1) M' V' ∧ D.main .gram=H.main .gram := by
  let f := front.length
  let A : List Code := [.branch guard (.reg .labels) (f+42)]
  have len : (front++A).length=f+1 := by rw [List.length_append];rfl
  have mid : (front++A++body).length=f+36 := by rw [List.length_append,len];rfl
  have l : i<2*grand J.u := by rw [totalColumns J.u J.even];exact ok
  have t0 := branch (C:=C) (I:=I) (σ:=σ) (j:=f+42) (pc.down (show front.length+0≤front.length+41 by omega))
    (WordBootCell.embedded front (loop front.length) tail 0 (by rw [length];decide))
    h.ready (room.down (by omega)) (Nat.le_of_lt l)
  rw [ite_eq_right (Nat.ne_of_lt l)] at t0
  obtain ⟨T,q,t1,b1,k,eq,one,state⟩ := advanceAt (C:=C) (I:=I) (σ:=σ)
    (front++A) (again f++tail) (pc.down (by rw [len];exact Nat.le_of_lt (show f+1+34<f+41 by omega)))
    h ok p caps cap safe
  obtain ⟨D,t2,live,tab,kept⟩ := returnAt (C:=C) (I:=I) (σ:=σ)
    (front++A++body) tail f (pc.down (by rw [mid])) k state one h.ready.fixed.space
    (room.down (by omega)) (room.down (by omega))
  rw [len] at t1
  rw [mid] at t2
  simp only [loop,A,f,List.append_assoc] at t0 t1 t2 ⊢
  refine ⟨D,_,_,_,.more t0 (t1.append t2),le_trans ?_ (mono r w s (grand J.u) (Nat.le_of_lt l)),
    ⟨tab,dropped h.supply,live,?_⟩,?_⟩
  · omega
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [before _ _ (by omega),before _ _ (by omega)]
      exact h.rows _ lt
    simp [putAt]
  rw [kept,eq]


theorem preserved (p : Metadata J H.main) (e : D.main .gram=H.main .gram) :
    Metadata J D.main := by
  have q (i j k) : get D.main .gram i j k=get H.main .gram i j k := by unfold get;rw [e]
  exact ⟨fun i h=>(q _ _ _).trans (p.coord i h),fun i h=>(q _ _ _).trans (p.buddy i h),
    fun i h=>(q _ _ _).trans (p.direct i h),fun i h=>(q _ _ _).trans (p.indirect i h),
    fun i h=>(q _ _ _).trans (p.swing i h),(q _ _ _).trans p.line,(q _ _ _).trans p.top,
    (q _ _ _).trans p.mate⟩

theorem sweep (front tail : List Code) (pc : Small b (front.length+41))
    (h : Built J L H r w s K i M V) (p : Metadata J H.main)
    (caps : ∀j,(Launch.ext J.u L j).natAbs≤B) (cap : 3*B≤K)
    (safe : Linear.RoomFor b 7 4 K w 2 1) (room : Small b (s+grand J.u+2*grand J.u+1))
    (left : Nat) (eq : i+left=span J.u) :
    ∃D q M' V',Run C I (front++loop front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+42))) q ∧ q≤12+left*rate r w s (grand J.u) ∧
      Built J L D r w s K (span J.u) M' V' ∧ D.main .gram=H.main .gram := by
  induction left generalizing H i M V with
  | zero =>
    have e : i=2*grand J.u := by rw [totalColumns J.u J.even];exact eq
    have t := branch (C:=C) (I:=I) (σ:=σ) (j:=front.length+42)
      (pc.down (show front.length+0≤front.length+41 by omega))
      (WordBootCell.embedded front (loop front.length) tail 0 (by rw [length];decide))
      h.ready (room.down (by omega)) (Nat.le_of_eq e)
    rw [ite_eq_left e] at t
    refine ⟨H,12,M,V,.one t,by omega,?_,rfl⟩
    rw [←eq];exact h
  | succ left ih =>
    obtain ⟨E,q,M',V',t0,b0,g,kept⟩ := lap (C:=C) (I:=I) (σ:=σ)
      front tail pc h (by omega) p caps cap safe room
    obtain ⟨D,v,N,U,t1,b1,d,free⟩ := ih g (preserved p kept) (by omega)
    exact ⟨D,_,N,U,t0.append t1,by rw [Nat.succ_mul];omega,d,free.trans kept⟩

def execute (p : Nat) := start++loop (p+6)
theorem size (p : Nat) : (execute p).length=48 := rfl

theorem native (front tail : List Code) (pc : Small b (front.length+47)) {A : File b}
    (a : Launch.Seeded J.u L A H r w K) (p : Metadata J H.main)
    (caps : ∀j,(Launch.ext J.u L j).natAbs≤B) (cap : 3*B≤K)
    (safe : Linear.RoomFor b 7 4 K w 2 1) (room : Small b (r*w+1+grand J.u+2*grand J.u+1))
    (space : Small b 66) (cover : grand J.u≤r*w) :
    ∃D q M' V',Run C I (front++execute front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+48))) q ∧
      q≤22+span J.u*rate r w (r*w+1) (grand J.u) ∧
      Built J L D r w (r*w+1) K (span J.u) M' V' ∧ D.main .gram=H.main .gram := by
  have len : (front++start).length=front.length+6 := by rw [List.length_append];rfl
  obtain ⟨tab,sup⟩ := obtainTable a cover
  obtain ⟨T,t0,live,data,kept⟩ := startAt (C:=C) (I:=I) (σ:=σ) front
    (loop (front.length+6)++tail) (pc.down (by omega)) tab a.fit a.out a.number space
  have startok : Built J L T r w (r*w+1) K 0 (Launch.panel J.u L r w) (unitStore r w) :=
    ⟨data,sup,live,fun _ h=>False.elim (by omega)⟩
  obtain ⟨D,v,N,U,t1,b1,d,free⟩ := sweep (C:=C) (I:=I) (σ:=σ)
    (front++start) tail (pc.down (by rw [len])) startok
    (preserved (H:=H) (D:=T) p (by rw [kept])) caps cap safe room (span J.u) (Nat.zero_add _)
  rw [len] at t1
  simp only [execute,List.append_assoc] at t0 t1 ⊢
  exact ⟨D,_,N,U,t0.append t1,by omega,d,by rw [free,kept]⟩

#print axioms native

end WordRAM.Native.Birth
