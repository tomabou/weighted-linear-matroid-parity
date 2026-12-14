import PortShadowReturn
import PortChartGaugeTrimClose
/-! Preserve the exact installed card directory, physical allocation
guard and active signed post cache across the return copy. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortGauge
open PortGauge.Trim (Last Region)
open PortGauge.Reroll (seek seekRun takeWord takeWordRun control controlEq)
open PortChart.Exit (Harvest rack reserve)
open PortChart.Exit.Reopen.Gauge
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {h : Harvest F P} {p₀ : Region} {routes : Nat→List Nat}
open PortGauge.Form (Booklet)
variable {ks : List Nat}

theorem heldCards (f : Only x y D n) (off : D+2*n≤B) (lo : 49≤B)
    (h₀ : Booklet x N S E A w B ks) (e : B+7*ks.length≤E) :
    Booklet y N S E A w B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at e
    have g := h₀.1
    have eq := f.ix (B+3) (by omega)
    have d := g.first
    have l := g.last
    have paid : Deck.value y B=Deck.value x B := by
      rw [Deck.value,Deck.value,f.val _ (by omega),f.val _ (by omega)]
    refine ⟨⟨⟨g.base.low,g.base.top,paid.trans g.base.pay,by rw [eq];exact g.base.addr,?_⟩,
      (f.ix _ (by omega)).trans g.pivot,(f.ix _ (by omega)).trans g.mode,
      by rw [eq];exact d,by rw [eq];exact l⟩,ih (by omega) (by omega) h₀.2 (by omega)⟩
    intro i m
    rw [eq,f.ix _ (by omega),g.base.data _ m]

theorem keepPost (c : Only x y p₀.old (physical u.n)) (m : Last t u h p₀ x)
    (apart : p₀.old+2*physical u.n≤p₀.B) : Last t u h p₀ y := by
  have low := StencilPivotWindow.ceiling t
  have ctrl := controlEq t u.n
  have order := m.place.order
  have above := m.place.oldPaid
  have span := m.place.endAt
  refine ⟨m.place,by rw [c.ix _ (by omega)];exact m.room,
    Trim.held m.ctrl (fun _ l _=>c.ix _ (by omega)),
    (c.ix _ (by omega)).trans m.old,
    Trim.rawMove m.raw (fun _ l _=>c.ix _ (by omega)),
    heldCards c apart (by omega) m.book (by omega),
    m.addr.move (fun _ l _=>c.ix _ (by omega)),?_⟩
  intro i im
  rw [←m.signed _ im,Cache.raw,Cache.raw,Deck.value,Deck.value,
    c.val _ (by omega),c.val _ (by omega)]

#print axioms heldCards
#print axioms keepPost

end PortShadow
