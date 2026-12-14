import PortChartBearingTurn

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

theorem untouchedReal (a : h.Sound sc u s w) (on : x∈ends (graph u))
    (off : x∉h.board.R++h.board.Z) : (reserve h.board).p x = h.ledger.p x := by
  have u := Desk.realAxis (a:=h.front.desk) (a.phase.base.armed.ready.table.part.subset on)
  apply Heritage.steady a.annotation a.capital (((decks h).1.append (decks h).2).subset u)
  exact fun m=>off (a.selectedReal.mpr ⟨on,a.exact.2.2.1.mem_iff.mpr m⟩)

theorem shortCode (a : h.Sound sc u s w) (mk : k∈h.board.cs) (t : Ground u h.ledger k l)
    (inL : 2*l∈h.board.R++h.board.Z) (inR : 2*l+1∈h.board.R++h.board.Z) :
    Enc sc (h.ledger.p (2*l)+h.ledger.p (2*l+1))
      (code (ParityGrowth.digit l (h.shiftDigits k l)) (List.range (grand u))) := by
  have bound := realBound a.phase.even t.1
  have e : 2*l/2=l := by omega
  have n : l<grand u := by omega
  have hit : 2*l∈h.cutReal k := List.mem_filter.mpr ⟨inL,(a.realZone t.1).trans t.2⟩
  have choose : h.shiftDigits k l=coeff h.board.B l := ite_eq_left hit
  have shift : coeff h.board.B' l = -h.shiftDigits k l := by
    have x := a.shiftTurn t.1 t.2
    rw [choose,ite_eq_right (liveCoeff _ _)] at x
    rw [choose]
    exact x
  have idle := quietAfter a mk l (by rw [pointwise a mk];exact t)
  have old := a.vault.ordinary a.phase.even bound (by rw [e];exact idle)
  have mate : ForestLine.mate (2*l)=2*l+1 := by unfold ForestLine.mate;omega
  rw [mate,e] at old
  change Enc sc (h.board.signed (2*l)+h.board.signed (2*l+1))
    (code (ParityGrowth.digit l (coeff h.board.B' l)) (List.range (grand u))) at old
  rw [a.flipped inL,a.flipped inR,shift] at old
  have back := ParityPriceRead.neg sc old
  have val : ∀ a₀ : Int,code (ParityGrowth.digit l a₀) (List.range (grand u))=a₀*32^l := by
    intro a₀
    rw [List.range_eq_range']
    have z := ParityPriceDigits.digit l _ 0 a₀ n
    simp only [Nat.zero_add] at z
    exact z
  rw [val,Int.neg_mul,Int.neg_neg] at back
  rw [val]
  have dif : ∀ x y : Lex P,-(-x+ -y)=x+y := by intros;grind only
  rw [dif] at back
  exact back

theorem shortMove (a : h.Sound sc u s w) (mk : k∈h.board.cs) (t : Ground u h.ledger k l)
    (z : Disc) :
    let z₁ := z.turn (h.shiftDigits k)
    Enc sc (h.ledger.p (point l (!z.parity l))-
      (reserve h.board).p (point l (!z₁.parity l)))
      (code (ParityGrowth.digit l (h.shiftDigits k l)) (List.range (grand u))) := by
  have bound := realBound a.phase.even t.1
  have e : ParityCode.pair l∈graph u := PortLaunch.fullPair a.phase.even (by omega)
  have both : 2*l∈h.board.R++h.board.Z ↔ 2*l+1∈h.board.R++h.board.Z :=
    notSplit (a.interiorPair mk e ((a.realZone t.1).trans t.2)).2.1
  have digit := chosenDigit (k:=k) a t.1
  dsimp only [Disc.turn]
  by_cases yes : 2*l∈h.board.R++h.board.Z
  · rw [ite_eq_left ⟨yes,t.2⟩] at digit
    rw [ite_eq_right (show h.shiftDigits k l≠0 by rw [digit];exact liveCoeff _ _)]
    have p := shortCode a mk t yes (both.mp yes)
    have eq : h.ledger.p (point l (!z.parity l))-
        (reserve h.board).p (point l (!(!z.parity l))) =
        h.ledger.p (2*l)+h.ledger.p (2*l+1) := by
      have L : (reserve h.board).p (2*l)= -h.ledger.p (2*l) := a.flipped yes
      have R : (reserve h.board).p (2*l+1)= -h.ledger.p (2*l+1) := a.flipped (both.mp yes)
      cases v : z.parity l <;> simp [point] <;> grind only
    rw [eq]
    exact p
  rw [ite_eq_right (fun p=>yes p.1)] at digit
  have off : 2*l+1∉h.board.R++h.board.Z := fun m=>yes (both.mpr m)
  have role : (reserve h.board).p (point l (!z.parity l))=h.ledger.p (point l (!z.parity l)) := by
    unfold point
    split
    · exact untouchedReal a t.1 yes
    exact untouchedReal a (bothEnds e).2 off
  have zero : ParityGrowth.digit l 0=fun _=>0 := by
    funext i;simp [ParityGrowth.digit]
  rw [ite_eq_left digit,role,digit,zero,PortChartRebase.zeroCode]
  change (_:Lex P).aux=_
  rw [IntModule.zero_zsmul]
  have eq : ∀ x : Lex P,x-x+(x-x)=0 := by intros;grind only
  rw [eq]
  rfl

theorem rotateSimple (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z)
    (t : Plain u (reserve h.board) k l) :
    let w₁ := reserve h.board
    let z₁ := z.turn (h.shiftDigits k)
    z₁.wheel.use (2*l) ∧ (∀i,z₁.wheel.Slot (Ground u w₁ k) (2*l) i ↔ i=l) ∧
    Charge u w₁ k z₁ sc (2*l) (point l (!z₁.parity l)) := by
  have old := simpleSide a mk t
  obtain ⟨use,slot,fee⟩ := v.plain _ old
  dsimp only
  rw [pointwise a mk]
  refine ⟨use,slot,rotateCharge a mk fee (ParityGrowth.digit l (h.shiftDigits k l)) ?_
    (shortMove a mk old.1 z)⟩
  intro i
  by_cases eq : i=l
  · subst i
    rw [ParityGrowth.digit,ite_eq_left rfl,ite_eq_left ((slot _).mpr rfl).2]
  rw [ParityGrowth.digit,ite_eq_right eq]
  split
  next own =>
    apply Classical.byContradiction
    intro nz
    have ne : h.shiftDigits k i≠0 := Ne.symm nz
    obtain ⟨m,z,_⟩ := a.shiftUsed ne
    exact eq ((slot i).mp ⟨⟨groundLine a.phase.even z,m⟩,own⟩)
  rfl

structure Positioned (sc : Scalars P) (u : Input F P) (g : Tray F) (w : Books P)
    (k : Nat) (z : Disc) : Prop where
  fact : Bearings sc u g.B w k z
  exposed : ∀ x,w.sets k x=true → Gauge.exposed g w k x → Admits sc u g.B w k z x

def PositionedAll (sc : Scalars P) (u : Input F P) (g : Tray F) (w : Books P) :=
  ∀k∈w.cs,∃z,Positioned sc u g w k z

theorem Positioned.turned (v : Positioned sc u h.front.desk.shelf h.ledger k z)
    (a : h.Sound sc u s w) (busy : h.Busy u) (m : k∈h.board.new) :
    Bearings sc u h.board.B' (reserve h.board) k (z.turn (h.shiftDigits k)) :=
  ⟨rotateChart a m busy v.fact v.exposed,rotateTotal a (a.visitedFee m).1 v.fact,
    fun _ c=>rotateMarked a (a.visitedFee m).1 v.fact c,
    fun _ p=>rotateSimple a (a.visitedFee m).1 v.fact p⟩

theorem positionedWords (a : h.Sound sc u s w) (busy : h.Busy u)
    (old : PositionedAll sc u h.front.desk.shelf h.ledger) :
    NewWords sc u h routes := by
  apply chartWords a busy
  intro k m
  obtain ⟨z,t⟩ := old k (a.visitedFee m).1
  exact ⟨_,t.turned a busy m⟩

theorem positionedRestart (a : h.Sound sc u s w) (busy : h.Busy u)
    (old : PositionedAll sc u h.front.desk.shelf h.ledger)
    (entries : ∀ k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (base : OpenPhase sc u s w) (first : Roots sc u s) :
    let g := post h routes
    let f := stage u g (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)
    Station sc u f (reserve h.board) ∧ Free u f.desk f.mark ∧ Roots sc u f ∧ g.B=h.board.B' ∧
      Tour sc u (reserve h.board) (selector h) (rack h.board) g (reserve h.board).cs.reverse :=
  Heritage.reenter a busy entries (positionedWords a busy old) base first

#print axioms untouchedReal
#print axioms shortCode
#print axioms shortMove
#print axioms rotateSimple
#print axioms Positioned.turned
#print axioms positionedWords
#print axioms positionedRestart
end PortChart.Exit.Reopen.Gauge
