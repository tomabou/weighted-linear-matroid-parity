import WordGaugeTable
import WordGram
import PortChartContactRotate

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

open WordGram

/-- First variable `g` is only needed to establish the two bounds on the
fixed price bank, never to interpret the moving matrix. -/
structure Bank (sc : Scalars P) (n : Nat) (w : Books P) : Prop where
  axis : ∀ k∈w.cs,∀ x,w.sets k x=true → Fine sc n (center w x) 4
  cut : ∀ k∈w.cs,Fine sc n (target w k) 8

theorem contact (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger) :
    Bank sc (grand u) (reserve h.board) := by
  have bear : ∀ k∈(reserve h.board).cs,∃ z,
      Bearings sc u (rack h.board).B (reserve h.board) k z := by
    intro k m
    change k∈(h.board.old++h.board.new).reverse at m
    rcases List.mem_append.mp (List.mem_reverse.mp m) with mk|mk
    · obtain ⟨Z,p⟩ := pos _ (Heritage.labelContact a mk)
      exact ⟨Z,(inheritedPositionContact a mk p).fact⟩
    obtain ⟨Z,p⟩ := pos k (a.visitedFee mk).1
    exact ⟨_,p.turnedContact a busy mk⟩
  have idle : ∀ k∈(reserve h.board).cs,Quiet u (rack h.board).B (reserve h.board) k := by
    intro k m
    exact quietAfterContact a (a.annotation.all.subset (List.mem_reverse.mp m))
  exact ⟨fun _ mk _ on=>axisFine a.vault a.phase.even bear idle mk on,
    fun _ mk=>cutFine a.vault a.phase.even bear idle mk⟩

abbrev Label := Sum Nat Nat
def price (w : Books P) : Label → Lex P
  | .inl x => center w x
  | .inr k => target w k

noncomputable def table (sc : Scalars P) (n : Nat) (w : Books P) (l : Label) :=
  digits sc n (price w l)
def query (k x : Nat) : Terms Label := [(.inl x,1),(.inr k,-1)]

variable {J : Type} {cells : J → List Nat} {bs : List J} {G : J → Label → Label → Int}

def consult (V : Label → Nat → Int) (cells : J → List Nat) (bs : List J)
    (G : J → Label → Label → Int) (k x : Nat) :=
  scan V cells G (query k x) bs

theorem read_bound (V : Label → Nat → Int) (width : ∀ b∈bs,(cells b).length ≤ m) :
    (consult V cells bs G k x).2 ≤ bs.length * 4 + 2*m :=
  WordGram.scan_reads V cells G (query k x) bs m width

theorem exact_aux (V : Label → Nat → Int) (cover : bs.flatMap cells=List.range n)
    (valid : ∀ b∈bs,G b=gram V (cells b)) :
    (consult V cells bs G k x).1=.eq ↔
    ∀ i∈List.range n,V (.inl x) i=V (.inr k) i := by
  rw [consult,scan_correct V cells G _ _ valid,cover,lexSign_eq]
  simp only [query,combination]
  constructor <;> intro e i m <;> specialize e i m <;> omega

/-- A replacement for the old price test. Its argument `ok` can be
instantiated by a table of equality classes or by a block Gram scan. -/
def test (w : Books P) (ok : Nat→Nat→Bool) (g : Tray F) (k x : Nat) :=
  w.sets k x && (decide ((center w x).main=(target w k).main) && ok k x) &&
    decide (get g w k (tip w k) x≠0)

def choose (w : Books P) (ks : List Nat) (ok : Nat→Nat→Bool) : Pick F :=
  fun g k => if k ∈ ks then g.axes.find? (test w ok g k) else none

def Represents (sc : Scalars P) (n : Nat) (w : Books P) (ok : Nat→Nat→Bool) :=
  ∀ k∈w.cs,∀ x,w.sets k x=true →
    (ok k x = true ↔ ∀ i∈List.range n,table sc n w (.inl x) i=table sc n w (.inr k) i)

theorem Bank.correct (bank : Bank sc n w) (d : Docket w)
    {ok : Nat→Nat→Bool} (rep : Represents sc n w ok)
    (mk : k∈w.cs) : test w ok g k x = Spine.candidate (depths w) w g k x := by
  by_cases inside : w.sets k x=true
  · apply Bool.eq_iff_iff.mpr
    simp only [test,Spine.candidate,Bool.and_eq_true,decide_eq_true_eq,translated d mk inside,
      Fine.agree (bank.axis k mk x inside) (bank.cut k mk) (by decide) (by decide),rep _ mk _ inside]
    rfl
  simp [test,Spine.candidate, Bool.eq_false_iff.mpr inside]

theorem Bank.same (bank : Bank sc n w) (d : Docket w)
    {ok : Nat→Nat→Bool} (rep : Represents sc n w ok)
    {ks : List Nat} (sub : ks⊆w.cs) :
    choose (F:=F) w ks ok = Spine.first w ks := by
  funext g k
  unfold choose Spine.first Spine.pick
  split
  next m => rw [show test w ok g k = Spine.candidate (depths w) w g k from
    funext (fun _=>bank.correct d rep (sub m))]
  rfl

theorem same_contact (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    {ok : Nat→Nat→Bool} (rep : Represents sc (grand u) (reserve h.board) ok) :
    choose (reserve h.board) h.board.new ok = selector h :=
  (contact a busy pos).same (Docket.vault a.vault) rep
    (fun _ m=>List.mem_reverse.mpr (List.mem_append_right _ m))

theorem gram_contact (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    (cover : bs.flatMap cells=List.range (grand u))
    (valid : ∀ b∈bs,G b=gram (table sc (grand u) (reserve h.board)) (cells b)) :
    choose (reserve h.board) h.board.new
      (fun k x=>decide ((consult (table sc (grand u) (reserve h.board)) cells bs G k x).1=.eq))
      = selector h := by
  apply same_contact a busy pos
  intro k _ x _
  rw [decide_eq_true_eq]
  exact exact_aux _ cover valid

#print axioms gram_contact
#print axioms read_bound
end PortChart.Exit.Reopen.Gauge.Word
