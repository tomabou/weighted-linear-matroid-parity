import PortChartNewSign
import PortChartGaugeParents

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

/-- A constituent is rendered on the opposite side exactly when its two
physical basis labels were exchanged. -/
def Disc.turn (z : Disc) (f : Nat→Int) : Disc :=
  ⟨z.wheel.moved f,fun l=>if f l=0 then z.parity l else !z.parity l⟩

omit [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem codePlus {f g : Nat→Int} {L : List Nat} {x y : Lex P}
    (a : Enc sc x (code f L)) (b : Enc sc y (code g L)) :
    Enc sc (x+y) (code (fun i=>f i+g i) L) := by
  rw [ParityChain.code_add _ _ f g (fun _ _=>rfl)]
  exact ParityPriceRead.add sc a b

omit [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem codeLess {f g : Nat→Int} {L : List Nat} {x y : Lex P}
    (a : Enc sc x (code f L)) (b : Enc sc y (code g L)) :
    Enc sc (x-y) (code (fun i=>f i-g i) L) := by
  rw [PortChartRebase.codeMinus,Int.sub_eq_add_neg,show x-y=x+ -y by grind only]
  exact ParityPriceRead.add sc a (ParityPriceRead.neg sc b)

theorem pointwise (a : h.Sound sc u s w) (mk : k∈h.board.cs) :
    Ground u (reserve h.board) k = Ground u h.ledger k := by
  funext i
  apply propext
  by_cases eq : 2*i∈ends (graph u)
  · simp only [Ground,Heritage.lines a mk eq]
  simp [Ground,eq]

theorem simpleSide (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (p : Plain u (reserve h.board) k i) : Plain u h.ledger k i := by
  refine ⟨(pointwise a mk) ▸ p.1,?_⟩
  intro j ch
  rw [←Heritage.lines a ch.key p.1.1]
  exact p.2 j ((Heritage.children a mk).mpr ch)

theorem rotateChart (a : h.Sound sc u s w) (m : k∈h.board.new) (busy : h.Busy u)
    (v : Bearings sc u h.board.B h.ledger k z)
    (held : ∀ x,h.ledger.sets k x=true → exposed h.front.desk.shelf h.ledger k x →
      Admits sc u h.board.B h.ledger k z x) :
    (z.turn (h.shiftDigits k)).wheel.Chart (List.range (grand u)) (coeff h.board.B')
      (Ground u (reserve h.board) k) := by
  have mk := (a.visitedFee m).1
  obtain ⟨y,cross,_,visible,eq⟩ := OldCross.oldCrossAnchor a busy m
  have p := held y cross.2.1 visible
  unfold Admits at p
  rw [eq] at p
  rw [pointwise a mk]
  apply v.chart.certified p _ _ (a.shiftEnc mk) (fun _ h=>a.shiftTurn h.1 h.2) (smallCoeff _)
  · intro l
    by_cases nz : h.shiftDigits k l=0
    · exact .inl nz
    exact .inr (.inl (a.shiftUsed nz).2.2)
  intro l no
  apply Classical.byContradiction
  intro nz
  obtain ⟨yes,m,_⟩ := a.shiftUsed (k:=k) nz
  exact no ⟨groundLine a.phase.even m,yes⟩

theorem rotateTotal (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z) :
    let r := reserve h.board
    Enc sc (-(r.p (tip r k)+r.p (tip r k)))
      (code (z.turn (h.shiftDigits k)).wheel.total (List.range (grand u))) := by
  have fee := codePlus (a.shiftEnc mk) (a.shiftEnc mk)
  have f := codeLess v.total fee
  dsimp only
  rw [deltaTip a mk]
  have eq : (z.turn (h.shiftDigits k)).wheel.total=
      fun i=>z.wheel.total i - (h.shiftDigits k i+h.shiftDigits k i) := by
    funext i
    change z.wheel.total i-2*h.shiftDigits k i=_
    omega
  rw [eq]
  have ne : ∀ x y : Lex P,-(x+y+(x+y))= -(x+x)-(y+y) := by intros; grind only
  rw [ne]
  exact f

theorem rotateCharge (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (old : Charge u h.ledger k z sc j x) (q : Nat→Int)
    (own : ∀i,q i=if z.wheel.own i=j then h.shiftDigits k i else 0)
    (fee : Enc sc (h.ledger.p x - (reserve h.board).p y) (code q (List.range (grand u)))) :
    Charge u (reserve h.board) k (z.turn (h.shiftDigits k)) sc j y := by
  have eq : (z.turn (h.shiftDigits k)).wheel.side j true =
      fun i=>z.wheel.side j true i - (h.shiftDigits k i-q i) := by
    funext i
    change z.wheel.side j true i -
      (if z.wheel.own i=j then 0 else h.shiftDigits k i) = _
    rw [own]
    split <;> omega
  unfold Charge
  rw [deltaTip a mk,eq]
  have alg : ∀ x y u r : Lex P,-y-(u+r)=(-x-u)-(r-(x-y)) := by intros;grind only
  rw [alg (h.ledger.p x)]
  exact codeLess old (codeLess (a.shiftEnc mk) fee)

theorem deltaBud (a : h.Sound sc u s w) (mk : k∈h.board.cs) :
    h.ledger.p (bud h.ledger k)-(reserve h.board).p (bud (reserve h.board) k)=
      price h.board.a (h.cutReal k) := by
  have old := ((Docket.original a).both mk).2.2
  have after := ((Docket.vault a.vault).both (a.annotation.rosterOrder.mem_iff.mpr mk)).2.2
  rw [deltaTip a mk] at after
  have q : (reserve h.board).q k=h.ledger.q k := rfl
  grind only

omit [LT P] [Std.LawfulOrderLT P] in
theorem chosenDigit (a : h.Sound sc u s w) (mi : 2*i∈ends (graph u)) :
    h.shiftDigits k i =
      if 2*i∈h.board.R++h.board.Z ∧ h.ledger.sets k (2*i)=true then coeff h.board.B i else 0 := by
  simp only [Harvest.shiftDigits,Harvest.cutReal,List.mem_filter,a.realZone mi]

theorem rotateMarked (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z)
    (t : Child (reserve h.board) j k) :
    let v := reserve h.board
    let z₁ := z.turn (h.shiftDigits k)
    z₁.wheel.use (2*j+1) ∧ (∀i,z₁.wheel.Slot (Ground u v k) (2*j+1) i ↔ Ground u v j i) ∧
    Charge u v k z₁ sc (2*j+1) (bud v j) := by
  have d := (Heritage.children a mk).mp t
  obtain ⟨use,slot,ch⟩ := v.marked j d
  dsimp only
  rw [pointwise a mk,pointwise a d.key]
  refine ⟨use,slot,rotateCharge a mk ch (h.shiftDigits j) ?_ ?_⟩
  · intro i
    by_cases inD : z.wheel.own i=2*j+1
    · rw [ite_eq_left inD]
      by_cases inK : Ground u h.ledger k i
      · have inJ := (slot i).mp ⟨inK,inD⟩
        rw [chosenDigit a inK.1,chosenDigit a inK.1,inK.2,inJ.2]
      have on : h.shiftDigits k i=0 := by
        apply Classical.byContradiction
        intro nz
        obtain ⟨m,z,_⟩ := a.shiftUsed nz
        exact inK ⟨groundLine a.phase.even z,m⟩
      rw [on]
      apply Classical.byContradiction
      intro nz
      obtain ⟨m,z,_⟩ := a.shiftUsed nz
      exact inK ⟨groundLine a.phase.even z,d.below _ m⟩
    rw [ite_eq_right inD]
    apply Classical.byContradiction
    intro nz
    obtain ⟨m,z,_⟩ := a.shiftUsed nz
    exact inD ((slot i).mpr ⟨groundLine a.phase.even z,m⟩).2
  rw [deltaBud a d.key]
  exact a.shiftEnc d.key

#print axioms codePlus
#print axioms codeLess
#print axioms pointwise
#print axioms simpleSide
#print axioms rotateChart
#print axioms rotateTotal
#print axioms rotateCharge
#print axioms deltaBud
#print axioms chosenDigit
#print axioms rotateMarked
end PortChart.Exit.Reopen.Gauge
