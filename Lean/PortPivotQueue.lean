import PortPivotCursor

/-! The incumbent invariant: a real witnessed offer bounds every earlier minor, or the exact sentinel with no feasible earlier minor. Rank-zero and rank-one lines never create a fictitious bid. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

def takeBid (y : Ctrl F P) :=
  let z := idx (jump y 239) 240 30 (y.index 25)
  let z := idx z 241 31 (y.index 34)
  let z := idx z 242 32 (y.index 35)
  idx z 243 33 (y.index 28)

omit [DecidableEq F] [DecidableLE P] in
theorem Queue.skip (old : Queue u x y j) (bad : ∀ a b, ¬Minor u j a b) : Queue u x y (j+1) := by
  rcases old with ⟨missing,no⟩|⟨le,o,sl,lo⟩
  · refine .inl ⟨missing,?_⟩
    intro i hi a b m
    by_cases e : i=j
    · exact bad _ _ (e ▸ m)
    · exact no _ (by omega) a b m
  · refine .inr ⟨by omega,o,sl,?_⟩
    intro i hi a b m
    by_cases e : i=j
    · exact False.elim (bad _ _ (e ▸ m))
    · exact lo _ (by omega) a b m

omit [DecidableEq F] [DecidableLE P] in
theorem Queue.win (h : Queue u x y (count u)) (pos : 0 < u.m) (even : u.m%2=0) :
    Winner u x (record y) := by
  rcases h with ⟨_,no⟩|⟨_,o,_,lo⟩
  · have hj : u.g < count u := by unfold count;omega
    exact False.elim (no _ hj _ _ (penaltyOffer u hj (Nat.le_refl _)).toMinor)
  · exact ⟨o,fun _ _ _ m => lo _ m.line _ _ m⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Compare.real (s : Compare u x y j) :
    Offer u (current y).line (current y).top (current y).mate := by
  change Offer u (y.index 25) (y.index 34) (y.index 35)
  rw [s.openBid.ptr.line]
  exact s.offer

theorem takeSteps (s : Compare u x y j) :
    Segment (live tail sc u) (jump y 239) (takeBid y) 4 ∧
    Pointers u x (takeBid y) j (j+1) := by
  let r0 := jump y 239
  let r1 := idx r0 240 30 (y.index 25)
  let r2 := idx r1 241 31 (y.index 34)
  let r3 := idx r2 242 32 (y.index 35)
  let r4 := takeBid y
  have h1 : live tail sc u r0 = .step r1 := by rw [pc tail sc (n:=47) (y:=r0) rfl]; rfl
  have h2 : live tail sc u r1 = .step r2 := by rw [pc tail sc (n:=48) (y:=r1) rfl]; rfl
  have h3 : live tail sc u r2 = .step r3 := by rw [pc tail sc (n:=49) (y:=r2) rfl]; rfl
  have h4 : live tail sc u r3 = .step r4 := by rw [pc tail sc (n:=50) (y:=r3) rfl]; rfl
  have p0 : Pointers u x r0 j (j+1) := s.openBid.ptr.move
  have p1 : Pointers u x r1 j (j+1) := p0.edit (by decide)
  have p2 : Pointers u x r2 j (j+1) := p1.edit (by decide)
  have p3 : Pointers u x r3 j (j+1) := p2.edit (by decide)
  exact ⟨.go h1 (.go h2 (.go h3 (.go h4 (.stay _)))),p3.edit (by decide)⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
omit [DecidableEq F] in
theorem accept (s : Compare u x y j) (p : Written sc u x (grand u))
    (h : (record y).line < j → score u x (current y) ≤ score u x (record y)) :
    Queue u x (takeBid y) (j+1) := by
  have ptr := s.openBid.ptr
  have e : (current y).line = j := ptr.line
  have g : record (takeBid y) = current y := rfl
  right
  rw [g]
  refine ⟨by omega,s.real,?_,?_⟩
  · rw [e]; exact ptr.price
  · intro i hi a b m
    by_cases same : i=j
    · rw [same] at m ⊢
      have l := s.offer.cheapest p m
      change score u x ⟨y.index 25,y.index 34,y.index 35⟩ ≤ _
      rw [ptr.line];exact l
    · rcases s.openBid.old with ⟨_,no⟩|⟨prior,_,_,lo⟩
      · exact False.elim (no _ (by omega) _ _ m)
      · exact Std.IsPreorder.le_trans _ _ _ (h prior) (lo _ (by omega) _ _ m)

omit [DecidableEq F] in
theorem decline (s : Compare u x y j) (p : Written sc u x (grand u))
    (hj : (record y).line < j) (h : score u x (record y) ≤ score u x (current y)) :
    Queue u x y (j+1) := by
  have ptr := s.openBid.ptr
  rcases s.openBid.old with ⟨none,_⟩|⟨_,o,slot,lo⟩
  · have eq : (record y).line = count u := none
    have := s.offer.line
    omega
  · refine .inr ⟨by omega,o,slot,?_⟩
    intro i hi a b m
    by_cases same : i=j
    · rw [same] at m ⊢
      refine Std.IsPreorder.le_trans _ _ _ h ?_
      change score u x ⟨y.index 25,y.index 34,y.index 35⟩ ≤ _
      rw [ptr.line];exact s.offer.cheapest p m
    · exact lo _ (by omega) _ _ m

end PortPivot

