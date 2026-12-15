import WordGaugeMove
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}


variable {j A : Nat}

/-- A descriptor is an old physical address and a bounded additive
field. It requires no pre-contact raw p or q values. -/
inductive Shape {u : Input F P} (h : Harvest F P) (A : Nat) :
    Nat → Nat → (Nat→Int) → Prop
  | fixed (x : Nat) (real : x∈ends (graph u)) (skip : x∉h.board.R++h.board.Z) :
    Shape h A x x (fun _=>0)
  | mate (x : Nat) (sel : x∈h.board.R++h.board.Z) :
    Shape h A x (ForestLine.mate x)
      (fun i=> -ParityGrowth.digit (x/2) (h.shiftDigits A (x/2)) i)
  | top (k : Nat) (m : k∈h.board.cs) :
    Shape h A (tip (reserve h.board) k) (tip h.ledger k) (h.shiftDigits k)
  | bot (k : Nat) (m : k∈h.board.cs) :
    Shape h A (bud (reserve h.board) k) (bud h.ledger k) (fun i=> -h.shiftDigits k i)

theorem shape (a : h.Contact sc u) (axis : x∈(rack h.board).axes) (A : Nat) :
    ∃ y f, Shape (u:=u) h A x y f := by
  by_cases real : x∈ends (graph u)
  · by_cases sel : x∈h.board.R++h.board.Z
    · exact ⟨_,_,.mate x sel⟩
    exact ⟨_,_,.fixed x real sel⟩
  obtain ⟨k,m,side⟩ := dummyCabin a.vault axis real
  have mk := a.annotation.rosterOrder.mem_iff.mp m
  rcases side with rfl|rfl
  · exact ⟨_,_,.top _ mk⟩
  exact ⟨_,_,.bot _ mk⟩

variable {f : Nat→Int}

theorem Shape.difference (s : Shape (u:=u) h A x y f)
    (a : h.Contact sc u) (m : A∈h.board.cs) (on : (reserve h.board).sets A x=true) :
    WordOf sc (grand u) (H (reserve h.board) x-H h.ledger y) f 2 := by
  cases s with
  | fixed x r off =>
    have e := Heritage.depthEqContact a (a.vault.scope _
      (a.annotation.rosterOrder.mem_iff.mpr m) _ on)
    rw [h.ledger.present (a:=h.front.desk)
      (Desk.realAxis (a.phase.base.armed.ready.table.part.subset r))] at e
    have val : H (reserve h.board) x-H h.ledger x=0 := by
      change (reserve h.board).p x-depths (reserve h.board) x-
        (h.ledger.p x-depths h.ledger x)=0
      rw [e,untouchedRealContact a r off];grind only
    refine ⟨fun _=>Nat.zero_le _,?_⟩
    rw [val,ParityChain.code_zero _ _ (fun _ _=>rfl),Enc,IntModule.zero_zsmul]
    change (0:P)+0=0;grind only
  | mate _ sel => exact flipped a m on sel
  | top k mk =>
    rw [(Docket.vault a.vault).fromTip (a.annotation.rosterOrder.mem_iff.mpr mk),
      (Docket.originalContact a).fromTip mk,deltaStartContact a mk,←show delta h k=ParityBud.price h.board.a (h.cutReal k) from rfl,
      show start h.ledger k+delta h k-start h.ledger k=delta h k by grind only]
    exact shift a mk
  | bot k mk =>
    have val : H (reserve h.board) (bud (reserve h.board) k)-
        H h.ledger (bud h.ledger k) = -delta h k := by
      change (reserve h.board).p _-ancestorPay (reserve h.board) k-
        (h.ledger.p _-ancestorPay h.ledger k) = -delta h k
      rw [Heritage.ancestorEqContact a mk]
      have e := deltaBudContact a mk
      unfold delta;grind only
    rw [val];exact (shift a mk).negative

def prior (h : Harvest F P) (A y : Nat) := H h.ledger y-start h.ledger A

theorem Shape.carry (s : Shape (u:=u) h A x y f)
    (a : h.Contact sc u) (bank : Bank sc (grand u) (reserve h.board))
    (m : A∈h.board.cs) (on : (reserve h.board).sets A x=true)
    (top : root (reserve h.board) x=A) :
    Fine sc (grand u) (prior h A y) 8 ∧
    ∀i<grand u,table sc (grand u) (reserve h.board) (.inl x) i =
      digits sc (grand u) (prior h A y) i + (f i-h.shiftDigits A i) := by
  have move := (s.difference a m on).minus (shift a m)
  have e : H (reserve h.board) x-H h.ledger y-delta h A =
      center (reserve h.board) x-prior h A y := by
    rw [center,top,prior,deltaStartContact a m];unfold delta;grind only
  rw [e] at move
  exact previous (bank.axis _ (a.annotation.rosterOrder.mem_iff.mpr m) _ on) move (by decide)

theorem root_info (t : Topology w) (mk : k∈w.cs) (on : w.sets k x=true) :
    root w x∈w.cs ∧ w.sets (root w x) x=true := by
  obtain ⟨j,mj,below,e⟩ := common t mk
  rw [e _ on]
  exact ⟨mj,below _ on⟩

theorem carry_axis (a : h.Contact sc u) (bank : Bank sc (grand u) (reserve h.board))
    (mk : k∈(reserve h.board).cs) (on : (reserve h.board).sets k x=true) :
    let A := root (reserve h.board) x
    ∃ y f,Shape (u:=u) h A x y f ∧ Fine sc (grand u) (prior h A y) 8 ∧
    ∀i<grand u,table sc (grand u) (reserve h.board) (.inl x) i =
      digits sc (grand u) (prior h A y) i + (f i-h.shiftDigits A i) := by
  obtain ⟨m,p⟩ := root_info a.vault.top mk on
  obtain ⟨y,f,s⟩ := shape a (a.vault.scope _ mk _ on) (root _ x)
  exact ⟨y,f,s,s.carry a bank (a.annotation.rosterOrder.mem_iff.mp m) p rfl⟩

def priorFee (h : Harvest F P) (k : Nat) :=
  -(h.ledger.p (tip h.ledger k)+h.ledger.p (tip h.ledger k))

theorem carry_key (a : h.Contact sc u) (bank : Bank sc (grand u) (reserve h.board))
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    (mk : k∈(reserve h.board).cs) :
    let A := root (reserve h.board) (tip (reserve h.board) k)
    Fine sc (grand u) (prior h A (tip h.ledger k)) 8 ∧ Fine sc (grand u) (priorFee h k) 4 ∧
    ∀i<grand u,table sc (grand u) (reserve h.board) (.inr k) i =
      digits sc (grand u) (prior h A (tip h.ledger k)) i +
        digits sc (grand u) (priorFee h k) i - h.shiftDigits k i - h.shiftDigits A i := by
  let A := root (reserve h.board) (tip (reserve h.board) k)
  have old := a.annotation.rosterOrder.mem_iff.mp mk
  obtain ⟨m,p⟩ := root_info a.vault.top mk ((Docket.vault a.vault).both mk).1
  obtain ⟨oldFine,oldEq⟩ := (Shape.top (u:=u) (h:=h) (A:=A) _ old).carry a bank
    (a.annotation.rosterOrder.mem_iff.mp m) p rfl
  obtain ⟨z,b⟩ := pos _ old
  have fee : Fine sc (grand u) (priorFee h k) 4 := ⟨_,size b.fact.chart.span,b.fact.total⟩
  refine ⟨oldFine,fee,?_⟩
  have F : WordOf sc (grand u) (priorFee h k) (digits sc (grand u) (priorFee h k)) 4 :=
    fee.recover (by decide)
  have H : WordOf sc (grand u) (center (reserve h.board) (tip (reserve h.board) k))
      (digits sc (grand u) (center (reserve h.board) (tip (reserve h.board) k))) 4 :=
    (bank.axis _ mk _ ((Docket.vault a.vault).both mk).1).recover (by decide)
  have same := (H.minus F.negative).minus (shift a old)
  have val : center (reserve h.board) (tip (reserve h.board) k) - -priorFee h k - delta h k =
      target (reserve h.board) k+delta h k := by
    rw [target,priorFee,deltaTipContact a old]
    unfold delta;grind only
  have t := same.minus (shift a old)
  rw [val,show target (reserve h.board) k+delta h k-delta h k=target (reserve h.board) k by grind only] at t
  intro i mi
  have oldDigit := oldEq i mi
  unfold table price at oldDigit ⊢
  rw [t.decode (by decide) mi,oldDigit]
  dsimp only [A]
  omega

#print axioms carry_axis
#print axioms carry_key
end PortChart.Exit.Reopen.Gauge.Word
