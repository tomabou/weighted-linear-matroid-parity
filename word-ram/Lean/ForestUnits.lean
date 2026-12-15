import ForestBoxes

/-!
The Units contract at the very same dynamic chart. Parent existence
and depth decrease are established separately by the chronological
rank calculation. The actual outlets, increment equations and
reservation of the real lines are supplied here.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityUnits

variable {F P : Type} {u : Input F P} {x y k : Nat} {s : Pulse P}
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}


variable (h : Readout c q) (ch : q.Chronicle c s) (D : Nat → Nat)
  (prior : ∀ x y, x ∈ s.R → c.prev u t s (c.blockAt u x) = some y →
    y ∈ s.R ∧ D (c.blockAt u y) < D (c.blockAt u x))
  (ordinary : ∀ x, x ∈ s.R → ¬q.lines (x/2) → source t.B (x/2) = false →
    ∃ i, c.prev u t s (x/2) = some i ∧ q.Anchor s i (mate x))

include h ch in
theorem centerPrice (sx : x ∈ s.R) (inner : q.lines (x/2)) :
    value sc z s (s.h x) = code (q.node.tag x) (ids u) + contribution u sc t z c s (slot u) := by
  have live := ch.liveAt sx inner
  have fee := q.price x live
  rw [contribution,parentAt,h.parent]
  cases par : q.parent with
  | none =>
    rw [par,Edit.base] at fee
    change _ = _ + 0
    rw [Int.add_zero]
    exact ch.rootPrice (.inl live) fee
  | some p =>
    rw [par,Edit.base] at fee
    exact ch.localOld (.inl live) (.inr p.property) fee

include h ch ordinary in
theorem boxAt (sx : x ∈ s.R) :
    ∃ p, q.boxes c s (c.blockAt u x) = some p ∧
      Sends p x ∧ value sc z s (s.h x) = p.h x ∧
      p.h (enter p) + contribution u sc t z c s (c.blockAt u x) = 0 ∧
      p.forward = true ∧
      (∀ i, c.prev u t s (c.blockAt u x) = some i →
        Choice.gateAt u s (c.blockAt u x) = enter p) := by
  have mem := (ch.market.pattern.axes _ sx).1
  by_cases inner : q.lines (x/2)
  · rw [insideBlock h inner,boxes]

    rw [ite_eq_left rfl]
    have ok := boxReady (free:=q.notLiveBud) (ch.liveAt sx inner) (centerPrice h ch sx inner)
    exact ⟨_,rfl,ok.1,ok.2.1,ok.2.2,rfl,fun _ _ => ite_eq_left rfl⟩
  rw [outsideBlock h mem inner,boxes]

  rw [ite_eq_right (realId mem),dite_eq_left mem,ite_eq_right inner]
  by_cases src : source t.B (x/2) = true
  · rw [dite_eq_left src]
    have empty : c.prev u t s (x/2) = none := by
      rw [Choice.prev,ite_eq_right (realId mem),ite_eq_left src]
    have fee : value sc z s (s.h x) = code ((rootNode t.B (x/2) mem src).tag x) (ids u)
        + contribution u sc t z c s (x/2) := by
      rw [contribution,empty]
      change _ = _ + 0
      rw [Int.add_zero]
      exact ch.rootPrice (.inr ((plus u t.B z.h z.forest _).mpr ⟨mem,.inl src⟩))
        (ForestPlain.rootEnc w.form x mem src)
    have ok := boxReady (n:=rootNode t.B (x/2) mem src) (free:=awayBud mem) rfl fee
    exact ⟨_,rfl,ok.1,ok.2.1,ok.2.2,rfl,fun _ f => by rw [empty] at f; contradiction⟩
  rw [dite_eq_right src]
  have ns := Bool.eq_false_iff.mpr src
  obtain ⟨i,prev,anchor⟩ := ordinary x sx inner ns
  have live : (plainNode t.B s mem).live x :=
    ⟨rfl,by rw [chosenGate sx anchor.hidden mem]; exact (partner x).2⟩
  have fee : value sc z s (s.h x) = code ((plainNode t.B s mem).tag x) (ids u)
      + contribution u sc t z c s (x/2) := by
    rw [contribution,prev]
    exact ch.ordinaryPrice inner ns anchor
  have ok := boxReady (n:=plainNode t.B s mem) (d:=Choice.gateAt u s (x/2)) (free:=fun a => a.2 rfl) live fee
  exact ⟨_,rfl,ok.1,ok.2.1,ok.2.2,rfl,fun _ _ => rfl⟩

noncomputable def units (h : Readout c q) (ch : q.Chronicle c s) (D : Nat → Nat)
    (prior : ∀ x y, x ∈ s.R → c.prev u t s (c.blockAt u x) = some y →
      y ∈ s.R ∧ D (c.blockAt u y) < D (c.blockAt u x))
    (ordinary : ∀ x, x ∈ s.R → ¬q.lines (x/2) → source t.B (x/2) = false →
      ∃ i, c.prev u t s (x/2) = some i ∧ q.Anchor s i (mate x)) :
    Units (c.chart u t s) Nat where
  ls := ids u
  owner := c.owner u
  depth := D
  value := value sc z s
  prev := c.prev u t s
  unit := q.boxes c s
  privateLine := fun _ _ => privateLine h
  origin := bud u
  parent := fun x y sx p => (prior x y (sender.mp sx) p).imp_left sender.mpr
  ready := by
    intro x sx
    obtain ⟨p,e,r,fee,bal,_⟩ := boxAt h ch ordinary (sender.mp sx)
    have f : q.boxes c s ((c.chart u t s).block x) = some p := e
    rw [f]
    exact ⟨r,fee,bal⟩

include h ch D prior ordinary in
theorem unitGate (sx : x ∈ s.R) (e : c.prev u t s (c.blockAt u x) = some y)
    (p : Piece Nat (units h ch D prior ordinary).ls)
    (pin : (units h ch D prior ordinary).unit (c.blockAt u x) = some p) :
    Choice.gateAt u s (c.blockAt u x) = enter p ∧
    ParitySender.receives (units h ch D prior ordinary) p (Choice.gateAt u s (c.blockAt u x)) ∧
    p.h (Choice.gateAt u s (c.blockAt u x)) + value sc z s (s.h y) = 0 := by
  obtain ⟨p',f,_,_,bal,d,gate⟩ := boxAt h ch ordinary sx
  change q.boxes c s (c.blockAt u x) = some p at pin
  rw [pin] at f
  cases f
  rw [contribution,e] at bal
  refine ⟨gate y e,?_,?_⟩
  · simp only [ParitySender.receives,gate y e,ParityUnits.enter,d,↓reduceIte]
  · rw [gate y e]; exact bal

include h ch D prior ordinary in
theorem unitContact (sx : x ∈ s.R) (e : c.prev u t s (c.blockAt u x) = some y)
    (zero : s.h y + s.h (Choice.gateAt u s (c.blockAt u x)) = 0)
    {i : Nat} (si : i ∈ s.R) (tight : s.h i + s.h (Choice.gateAt u s (c.blockAt u x)) = 0)
    (p : Piece Nat (units h ch D prior ordinary).ls)
    (pin : (units h ch D prior ordinary).unit (c.blockAt u x) = some p) :
    ParitySender.receives (units h ch D prior ordinary) p (Choice.gateAt u s (c.blockAt u x)) ∧
    p.h (Choice.gateAt u s (c.blockAt u x)) + value sc z s (s.h i) = 0 := by
  have eq : s.h i = s.h y := by grind
  have sy := (prior x y sx e).1
  have same := ch.senderDistinct si sy (congrArg Lex.aux eq)
  rw [same]
  exact (unitGate h ch D prior ordinary sx e p pin).2

include h ch ordinary in
theorem gateChoice (sx : x ∈ s.R) (e : c.prev u t s (c.blockAt u x) = some y) :
    (if c.inside x then bud u else mate x) = Choice.gateAt u s (c.blockAt u x) := by
  by_cases inc : q.lines (x/2)
  · rw [h.mask,inside inc,ite_eq_left rfl,insideBlock h inc,Choice.gateAt,ite_eq_left rfl]
  have mem := (ch.market.pattern.axes _ sx).1
  rw [h.mask,outside inc,ite_eq_right (by decide),outsideBlock h mem inc]
  have ns : source t.B (x/2) = false := by
    apply Bool.eq_false_iff.mpr
    intro src
    rw [outsideBlock h mem inc,Choice.prev,ite_eq_right (realId mem),ite_eq_left src] at e
    contradiction
  obtain ⟨_,_,anchor⟩ := ordinary x sx inc ns
  exact (chosenGate sx anchor.hidden mem).symm

include h ch D prior ordinary in
theorem unitReceiver (sx : x ∈ s.R) (e : c.prev u t s (c.blockAt u x) = some y)
    {p : Piece Nat (units h ch D prior ordinary).ls}
    (pin : (units h ch D prior ordinary).unit (c.blockAt u x) = some p) :
    (if c.inside x then bud u else mate x) = enter p ∧ p.forward = true := by
  refine ⟨(gateChoice h ch ordinary sx e).trans (unitGate h ch D prior ordinary sx e p pin).1,?_⟩
  obtain ⟨p',f,_,_,_,d,_⟩ := boxAt h ch ordinary sx
  change q.boxes c s (c.blockAt u x) = some p at pin
  rw [pin] at f
  cases f
  exact d

#print axioms centerPrice
#print axioms boxAt
#print axioms unitGate
#print axioms unitContact
#print axioms gateChoice
#print axioms unitReceiver
end ForestLine.Post
