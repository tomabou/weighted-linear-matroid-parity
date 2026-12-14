import StencilRetire
import StencilInstall

/-!
Finish an automatically reset rank edit.  The *new* rank is zero
exactly on the reset branch; testing that register makes installation
of the new directory a charged instruction path, not an external
callback.  A register and field interval below the moving base is
preserved on either branch for use by the outer controller.
-/
namespace StencilRelink
open Lean.Grind StencilCode StencilPort StencilRankLayout StencilIndexState
  StencilQuiet StencilRetire ParityMachine
open RollCode (Tape setI)
open FiveStore (Store width augment)
open FiveStoreBudget (tick)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s s' : Store F} {N w D j : Nat} {t : Table}

structure Buffer (t : Table) (s : Store F) (N w D : Nat) (x : Tape F) : Prop where
  live : Live t s N w x
  directory : Indexed t N w D x
  ptr : D=x.ix (header t+5)+N
  small : width s<w

structure Frame (t : Table) (N D : Nat) (x y : Tape F) : Prop where
  alloc : x.ix 2≤y.ix 2
  keep : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+1) → y.mem i=x.mem i
  owners : y.ix (header t+4)=x.ix (header t+4) ∧ y.ix (header t+5)=x.ix (header t+5)
  free : ∀ i, D+N*9≤i → i<x.ix (header t+1) → y.ix i=x.ix i
  base : x.ix (header t+1)≤y.ix (header t+1)

omit [Field F] [DecidableEq F] in
theorem Frame.trans (a : Frame t N D x y) (b : Frame t N D y z) : Frame t N D x z :=
  ⟨Nat.le_trans a.alloc b.alloc,
    fun _ lo hi => (b.keep _ lo (Nat.lt_of_lt_of_le hi a.base)).trans (a.keep _ lo hi),
    ⟨b.owners.1.trans a.owners.1,b.owners.2.trans a.owners.2⟩,
    fun _ lo hi => (b.free _ lo (Nat.lt_of_lt_of_le hi a.base)).trans (a.free _ lo hi),
    Nat.le_trans a.base b.base⟩

omit [Field F] [DecidableEq F] in
theorem old (a : Stay t N x y) (ptr : D=x.ix (header t+5)+N) : Frame t N D x y :=
  ⟨a.alloc,a.keep,a.owners,fun _ _ _ => a.high _ (by omega),a.base⟩

omit [Field F] [DecidableEq F] in
theorem installed (h : StencilInstall.Output t N w D x y) : Frame t N D x y := by
  have fx : ∀ k, StencilIndexLive.keptAt t N x k → y.ix k=x.ix k := h.kept.fixed
  exact ⟨Nat.le_of_eq (fx 2 (by unfold StencilIndexLive.keptAt;omega)).symm,
    fun _ _ _ => congrFun h.mem _,⟨fx _ (by unfold StencilIndexLive.keptAt;omega),
      fx _ (by unfold StencilIndexLive.keptAt;omega)⟩,h.free,
    Nat.le_of_eq (fx _ (by unfold StencilIndexLive.keptAt;omega)).symm⟩

omit [DecidableEq F] in
theorem startSpace (x0 : Buffer t s N w D x) (r : Return t N w D j x y) :
    StencilInstall.Space t N w D y :=
  ⟨r.ready,by rw [r.frame.owners.1];exact x0.directory.labels.1,
    by rw [r.frame.owners.2];exact x0.ptr⟩

def stamp (x : Tape F) (v : Nat) := setI x 15 v

omit [Field F] [DecidableEq F] in
theorem held (x : Tape F) (v : Nat) : Hold x (stamp x v) := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro k h
  unfold Fixed at h
  simp [stamp,setI,put,show k≠15 by omega]

omit [Field F] [DecidableEq F] in
theorem remap (space : StencilInstall.Space t N w D x) (v : Nat) :
    StencilInstall.Space t N w D (stamp x v) := by
  have f : Stable x (stamp x v) := by
    intro k h
    simp [stamp,setI,put,show k≠15 by omega]
  have := (headroom t).1
  exact ⟨sameEligible space.eligible f,by rw [f _ (by omega)];exact space.offset,
    by rw [f _ (by omega)];exact space.ptr⟩

def body (t : Table) := StencilInstall.cmd t ;;ₜ .atom (.set 15 0)
def cmd (t : Table) := .atom (.set 15 1) ;;ₜ .loop 9 15 (body t)
def fee (N j : Nat) := 5+j*(256*N^2)

theorem run (x0 : Buffer t s N w D x) (r : Return t N w D j x y)
    (l : Live t s' N w y) (small : width s'<w) (trigger : width s'=0 ↔ j=1) :
    ∃ z, Runs (cmd t) y z (fee N j) ∧ Buffer t s' N w D z ∧ Frame t N D x z := by
  let a := stamp y 1
  have e : Eval (.atom (.set 15 1)) y a 1 := .atom _ _
  have h : Hold y a := held y 1
  have pre := startSpace x0 r
  have p : StencilInstall.Space t N w D a := remap pre 1
  have live := h.live l
  have fr : Frame t N D x a :=
    (old r.frame x0.ptr).trans (old (StencilDetach.unchanged l h) pre.ptr)
  have count := live.count
  have one : a.ix 15=1 := rfl
  by_cases reset : j=1
  · obtain ⟨b,⟨m,g,c⟩,u,v⟩ := StencilInstall.run live p
    let z := stamp b 0
    have f : Hold b z := held b 0
    have stay := StencilDetach.unchanged u f
    have up := installed v
    have bp : D=b.ix (header t+5)+N := by rw [up.owners.2];exact p.ptr
    have zp : D=z.ix (header t+5)+N := by rw [stay.owners.2];exact bp
    have go : a.ix 9<a.ix 15 := by omega
    have stop : z.ix 15≤z.ix 9 := Nat.zero_le _
    have bdy : Eval (body t) a z (m+1) := .seq g (.atom _ _)
    refine ⟨z,⟨_,e.seq (.again go bdy (.stop stop)),?_⟩,⟨f.live u,f.indexed u v.indexed,zp,small⟩,
      (fr.trans up).trans (old stay bp)⟩
    rw [reset,fee,Nat.one_mul]
    omega
  have j0 : j=0 := by have := r.bit;omega
  have stop : a.ix 15≤a.ix 9 := by omega
  exact ⟨a,⟨_,e.seq (.stop stop),by unfold fee;omega⟩,
    ⟨live,h.indexed l (r.same j0),p.ptr,small⟩,fr⟩

theorem trigger {u v : FiveStore.Vec F} (e : tick w s (.rank u v)=some (s',j)) :
    width s'=0 ↔ j=1 := by
  change some (FiveStoreBudget.rotate w (augment s u v))=some (s',j) at e
  unfold FiveStoreBudget.rotate at e
  split at e
  · cases e
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  cases e
  change width s+1=0 ↔ 0=1
  omega

#print axioms installed
#print axioms run
#print axioms trigger
end StencilRelink
