import WordThreadSearch
import WordSenderFocus

/-! Apply the native mixed Gram loop to the actual source snapshots.
One shared origin row works for both roles. For two senders, halve only
the auxiliary semantic scale, using singly rather than doubly weighted
relative digits. This avoids a second normalized origin and the ±32 edge. -/
namespace WordRAM.Native.Mixed
open Ordinary Lean.Grind ParityCode ParityPrice ParityGuard ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative WordRelative.Signed WordFredman Probe Threaded
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m w R W A pc done addr base d j : Nat} {H : File b} {σ : State b f}
  {M : Nat → Int} {V : Store} {prog : List Code} {r : Role} {xs : List Cell}


def halfAux (sc : Scalars P) (z : Lex P) : Lex P := ⟨z.main,sc.half z.aux⟩

def unit (sc : Scalars P) (r : Role) (z : Lex P) :=
  if r=.plus then halfAux sc z else z

theorem unit_sign (sc : Scalars P) (r : Role) (z : Lex P) :
    unit sc r z ≤ 0 ↔ z ≤ 0 := by
  unfold unit
  split
  · rw [ParityPrice.compare,ParityPrice.compare]
    change z.main ≤ 0 ∧ (0 ≤ z.main → sc.half z.aux ≤ 0) ↔
      z.main ≤ 0 ∧ (0 ≤ z.main → z.aux ≤ 0)
    have := sc.halves z.aux
    grind
  rfl

noncomputable def digit (h : Enabled T sc u a) (r : Role) (i : a.line.desk.s.Sender) (l : Nat) :=
  let v := h.catalogue.tree.digit i l
  if r=.plus then v else v+v

structure Projected (h : Enabled T sc u a) (r : Role) (j : Nat) (o v : Nat → Int) : Prop where
  origin : ∀ i, -16 ≤ o i ∧ o i ≤ 16
  partner : ∀ i, -12 ≤ v i ∧ v i ≤ 12
  points : ∀ i : a.line.desk.s.Sender,
    Tagged sc a.line.desk.s.ls (unit sc r (a.line.desk.s.g.h i.val + a.line.desk.s.g.h j))
      (fun l => o l + digit h r i l + v l) ∧
    WordTags.small32 (fun l => o l + digit h r i l + v l) a.line.desk.s.ls.reverse

theorem actual (h : Enabled T sc u a) :
    ∃ o, Tagged sc a.line.desk.s.ls a.line.desk.s.origin o ∧
    ∀ r : Role, r=.plus ∨ r=.idle → ∀ j ∈ a.line.desk.domain r, ∃ v, Projected h r j o v := by
  have q := h.reached.authorized.1.state.toRoundInvariant
  obtain ⟨o,tag,bnd⟩ := Signed.focus h.big h.even h.legal h.reached
  have labs : a.line.desk.s.ls = List.range (grand u) := q.folios.correspon.labels
  rw [←labs] at tag
  have ov : ∀ l, -16 ≤ o l ∧ o l ≤ 16 := fun l => by
    have := bnd l;have := Signed.center a.line.desk.shelf.B l;omega
  refine ⟨o,tag,?_⟩
  intro r which j mj
  obtain ⟨m,role⟩ := List.mem_filter.mp mj
  rw [decide_eq_true_eq] at role
  rcases which with rfl|rfl
  · let y : a.line.desk.s.Sender := ⟨j,role⟩
    let c := h.catalogue
    have atY (l) : -12 ≤ c.tree.digit y l ∧ c.tree.digit y l ≤ 12 := by
      have := c.tree.bounded y l;omega
    refine ⟨c.tree.digit y,ov,atY,?_⟩
    intro x
    have e := joined (joined tag (c.tree.encode c.equation x)) (c.tree.encode c.equation y)
    change ParityPriceRead.Enc sc (a.line.desk.s.origin+a.line.desk.s.origin+(a.line.desk.s.g.h x.val-a.line.desk.s.origin)+(a.line.desk.s.g.h j-a.line.desk.s.origin)) _ at e
    rw [show a.line.desk.s.origin+a.line.desk.s.origin+(a.line.desk.s.g.h x.val-a.line.desk.s.origin)+(a.line.desk.s.g.h j-a.line.desk.s.origin) =
      a.line.desk.s.g.h x.val + a.line.desk.s.g.h j by grind] at e
    constructor
    · change (sc.half (a.line.desk.s.g.h x.val + a.line.desk.s.g.h j).aux + sc.half (a.line.desk.s.g.h x.val + a.line.desk.s.g.h j).aux) +
        (sc.half (a.line.desk.s.g.h x.val + a.line.desk.s.g.h j).aux + sc.half (a.line.desk.s.g.h x.val + a.line.desk.s.g.h j).aux) =
        ParityRoute.code (fun l => o l + c.tree.digit x l + c.tree.digit y l) a.line.desk.s.ls • sc.unitW
      rw [sc.halves]
      exact e
    intro l _
    change -31 ≤ o l + c.tree.digit x l + c.tree.digit y l ∧
      o l + c.tree.digit x l + c.tree.digit y l ≤ 31
    have := ov l
    have := c.tree.bounded x l
    have := c.tree.bounded y l
    omega
  obtain ⟨v,t,b⟩ := Signed.exposed h.big h.even h.legal h.reached m role
  rw [←labs] at t
  refine ⟨v,ov,b,?_⟩
  intro x
  have z := Signed.mixed q x j o v tag t
    (fun i => by have := bnd i;omega) (fun i => by have := b i;omega)
  exact ⟨z.1,z.2.2⟩


variable {h : Enabled T sc u a} {o v : Nat → Int} {dec : Coord → Option Nat} {name : Cell → Nat}

def cmp (sc : Scalars P) (a : Sheet F P) (r : Role) (j : Nat) (name : Cell → Nat) (z : Cell) :=
  unit sc r (a.line.desk.s.g.h (name z)+a.line.desk.s.g.h j)

def atMost (a : Sheet F P) (j : Nat) (name : Cell → Nat) (z : Cell) :=
  decide (a.line.desk.s.g.h (name z) ≤ -a.line.desk.s.g.h j)

theorem test_exact (sc : Scalars P) (a : Sheet F P) (r : Role) (j : Nat) (name : Cell → Nat) :
    before (cmp sc a r j name) = atMost a j name := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [before,cmp,atMost,decide_eq_true_eq,unit_sign]
  grind only

structure View (h : Enabled T sc u a) (r : Role) (j : Nat) (o v : Nat → Int)
    (xs : List Cell) (name : Cell → Nat) (dec : Coord → Option Nat) (R w : Nat)
    (M : Nat → Int) (V : Store) (s t : Nat) : Prop where
  projected : Projected h r j o v
  order : xs.Pairwise (fun x y => a.line.desk.s.g.h (name x) ≤ a.line.desk.s.g.h (name y))
  full : ∀ i, a.line.desk.s.g.role i=.plus → ∃ z ∈ xs, name z=i
  active : ∀ z ∈ xs, a.line.desk.s.g.role (name z)=.plus
  decode : (WordRAM.order R w).filterMap dec = a.line.desk.s.ls.reverse
  imain : ∀ z ∈ xs, (WordSize.Axis.scalar sc).R (a.line.desk.s.g.h (name z)).main (M z.1+M z.2)
  jmain : (WordSize.Axis.scalar sc).R (a.line.desk.s.g.h j).main (-(M s+M t))
  itag : ∀ z, ∀ hz : z ∈ xs, ∀ c,
    V z.1 c = ((dec c).map (digit h r ⟨name z,active z hz⟩)).getD 0
  common : ∀ z ∈ xs, ∀ c, V z.2 c = ((dec c).map o).getD 0
  jtag : ∀ c, -(V s c + V t c) = ((dec c).map v).getD 0

variable {s t : Nat}

theorem View.matches (p : View h r j o v xs name dec R w M V s t)
    (z : Cell) (m : z ∈ xs) : Match sc R w M V z.1 z.2 s t (cmp sc a r j name z) := by
  let i : a.line.desk.s.Sender := ⟨_,p.active _ m⟩
  have tags := p.projected.points i
  have e := (WordSize.Axis.scalar sc).add (p.imain z m) p.jmain
  have main : (cmp sc a r j name z).main = (a.line.desk.s.g.h (name z)).main+(a.line.desk.s.g.h j).main := by
    unfold cmp unit
    split <;> rfl
  exact assemble p.decode (by rw [main,Int.sub_eq_add_neg];exact e)
    tags.1 tags.2 (p.itag _ m) (p.common _ m) p.jtag

theorem View.locate (view : View h r j o v xs name dec R w M V (index σ 5) (index σ 6))
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done prog) (start : At σ pc addr)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w W A M V) (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ d*fee R w+1 ∧
      Keep σ τ ∧ Banks J m R w W A M V ∧
      At τ done (base+(xs.filter (atMost a j name)).length) := by
  have sorted : prefixOK (before (cmp sc a r j name)) xs := by
    rw [test_exact]
    refine List.Pairwise.imp ?_ view.order
    intro i l e
    simp only [atMost,decide_eq_true_eq]
    exact Std.le_trans e
  simpa only [test_exact] using Mixed.locate (cmp sc a r j name) C I L start size sorted
    mem z p hu hv view.matches

#print axioms View.locate
#print axioms actual
end WordRAM.Native.Mixed
