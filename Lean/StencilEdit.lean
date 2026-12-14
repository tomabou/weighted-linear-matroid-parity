import StencilRelink

/-!
A composable rank, retireRow or retireCol call. A rank call consumes
the two loaded vectors. A retirement consumes just one raw label.
All calls return a live indexed buffer, including in the automatic
reset case. Both the count and the decision to re-index are executed.
-/
namespace StencilEdit
open Lean.Grind StencilCode StencilPort StencilRankLayout StencilIndexState
  StencilRelink ParityMachine
open StencilQuiet (Hold Fixed)
open RollCode (Tape setI)
open FiveStore (Store Op width)
open FiveStoreBudget (tick)
open TensorBlocks (Table)
open RollKernel (Recipe)

inductive Kind where
  | rank
  | retire (col : Bool)

inductive Input {F : Type} (x : Tape F) (N w : Nat) : Kind → Op F → Prop where
  | rank {u v : FiveStore.Vec F} (args : StencilRankWrite.Arguments x u v N w) :
      Input x N w .rank (.rank u v)
  | retire (col : Bool) {d : Nat} (key : x.ix 20=d) (bound : d<N) :
      Input x N w (.retire col) (StencilDetach.op F d col)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s s' : Store F} {N w D j q e d : Nat} {t : Table} {sh : TensorAVZ.Shape}
  {kind : Kind} {o : Op F}

omit [Field F] [DecidableEq F] in
theorem Input.credit (h : Input x N w kind o) : FiveStoreBudget.credit o=1 := by
  cases h with
  | rank => rfl
  | retire col => cases col <;> rfl

theorem Input.trigger (h : Input x N w kind o) (out : tick w s o=some (s',j)) :
    width s'=0 ↔ j=1 := by
  cases h with
  | rank => exact StencilRelink.trigger out
  | retire col =>
    rw [StencilRetire.exactTick] at out
    exact StencilRelink.trigger out

def resolve (t : Table) := .atom (.mov 21 20) ;;ₜ StencilRawRead.handles t
def overhead (t : Table) := 1+(5*(header t+8)+5)

theorem lookup (b : Buffer t s N w D x) (key : x.ix 20=d) (hd : d<N) :
    ∃ y, Runs (resolve t) x y (overhead t) ∧ Hold x y ∧ y.ix 20=D+d*9 := by
  let z := StencilCode.act x (.mov 21 20)
  have f : Hold x z := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold Fixed at h
    simp [z,StencilCode.act,setI,put,show k≠21 by omega]
  have i : z.ix 20=d := key
  have k : z.ix 21=d := key
  obtain ⟨y,e,a,g,_⟩ := StencilRawRead.resolve (f.indexed b.live b.directory).labels
    (by omega) (by omega)
  have h : Hold z y := by
    refine ⟨?_,fun l _ _ => congrFun a.mem l⟩
    intro l ok
    unfold Fixed at ok
    by_cases eq : l=9
    · subst l;exact a.count
    exact a.stable _ (by omega)
  exact ⟨y,(Runs.atom _ _).seq e,f.trans h,by rw [g,i]⟩

variable (a : Recipe sh q e)

def branch : Kind → Cmd
  | .rank => StencilTick.cmd a
  | .retire col => resolve a.tab ;;ₜ StencilRetire.cmd a col

def cmd (kind : Kind) := branch a kind ;;ₜ StencilRelink.cmd a.tab

def localCost (N w j : Nat) := overhead a.tab + StencilRetire.fee a N w j

def factor (t : Table) := 1305+overhead t

def fee (N w j : Nat) :=
  factor a.tab*(N*w)+j*(StencilRepeat.fee a N + 256*N^2)

theorem start (hu : w≤TensorAVZ.middle sh N) (room : N≤64*w*w)
    (b : Buffer a.tab s N w D x) (h : Input x N w kind o) :
    ∃ y s' j, tick w s o=some (s',j) ∧
      Runs (branch a kind) x y (localCost a N w j) ∧
      Live a.tab s' N w y ∧ width s'<w ∧ StencilRetire.Return a.tab N w D j x y := by
  cases h with
  | rank args =>
    obtain ⟨y,s',j,out,e,p,lt,g⟩ := StencilTickRead.run a hu b.live b.small args
    have refl : Stay a.tab N x x :=
      ⟨Nat.le_refl _,fun _ _ _ => rfl,⟨rfl,rfl⟩,fun _ _ => rfl,Nat.le_refl _⟩
    refine ⟨y,s',j,out,e.mono ?_,p,lt,StencilRetire.returnFrom b.directory refl g⟩
    unfold localCost StencilTick.fee StencilRetire.fee
    omega
  | retire col key hd =>
    obtain ⟨z,f,k,key'⟩ := lookup b key hd
    obtain ⟨y,s',j,out,e,p,lt,g⟩ := StencilRetire.run a col hu room (k.live b.live)
      (k.indexed b.live b.directory) b.small hd key'
    exact ⟨y,s',j,out,f.seq e,p,lt,⟨(StencilDetach.unchanged b.live k).trans g.frame,
      g.bit,g.ready,g.same,g.fresh⟩⟩

theorem charged (hn : 0<N) (hw : 0<w) (j : Nat) :
    localCost a N w j + StencilRelink.fee N j ≤ fee a N w j := by
  have pos := Nat.mul_pos hn hw
  have extra := Nat.le_mul_of_pos_right (overhead a.tab) pos
  unfold localCost StencilRetire.fee StencilRelink.fee fee factor
  rw [Nat.add_mul,Nat.mul_add j]
  omega

theorem run (hu : w≤TensorAVZ.middle sh N) (room : N≤64*w*w)
    (b : Buffer a.tab s N w D x) (h : Input x N w kind o) :
    ∃ y s' j, tick w s o=some (s',j) ∧
      Runs (cmd a kind) x y (fee a N w j) ∧
      Buffer a.tab s' N w D y ∧ Frame a.tab N D x y := by
  obtain ⟨z,s',j,out,g,p,lt,r⟩ := start a hu room b h
  obtain ⟨y,e,q,f⟩ := StencilRelink.run b r p lt (h.trigger out)
  have hn := Nat.lt_of_lt_of_le b.live.positive b.live.narrow
  exact ⟨y,s',j,out,(g.seq e).mono (charged a hn b.live.positive _),q,f⟩

#print axioms Input.credit
#print axioms lookup
#print axioms charged
#print axioms run
end StencilEdit
