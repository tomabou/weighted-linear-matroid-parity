import PortPackPublish
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000

open PortChart.Exit.Compact (height_eq)
open PortChart.Exit.Reopen (H)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


abbrev rawBook (h : Harvest F P) := reserve h.board
abbrev assign (u : Input F P) (h : Harvest F P) := axis (span u) (rawBook h)
abbrev book (u : Input F P) (h : Harvest F P) := accounts (span u) (rawBook h)
abbrev desk (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :=
  (PortChart.Exit.Compact.next u h routes).desk

structure Numbered (t : Table) (u : Input F P) (p : Region) (x z : Ctrl F P)
    (h : Harvest F P) (routes : Nat→List Nat) : Prop extends
    Published t u p x z (rawBook h) (assign u h) (cut (rawBook h)) (post h routes) where
  signed : PortShadow.SignedAt z p.old (desk u h routes) (book u h)
  prices : PortRefresh.Prices t u z (desk u h routes)

theorem mappedName (r : h.Restart sc u routes)
    (bound : ∀i∈(post h routes).axes,i<physical u.n)
    (mi : i∈(desk u h routes).shelf.axes) :
    i<physical u.n ∧ (assign u h).get i∈(post h routes).axes := by
  have names : Indexed (span u) (post h routes) (rawBook h) :=
    Indexed.station r.present.base r.present.even
  change i∈(chart (assign u h) (post h routes)).axes at mi
  rw [names.preserves.axes] at mi
  have p:=(assign u h).inverse.mp mi
  have le:=Nat.lt_of_lt_of_le (names.axisSmall.mpr p) (names.limit bound)
  rw [Alias.encode] at le
  exact ⟨le,p⟩

theorem number (r : h.Restart sc u routes) (old : Closed t u q h p routes x s)
    (layer : PortShadow.Layer (physical u.n) p.S p.D h x)
    (m : Lined t u p x y (rawBook h) (assign u h) (cut (rawBook h)) (post h routes))
    (prices : Quotes y z p (physical u.n) (assign u h) (post h routes).axes)
    (pub : Published t u p x z (rawBook h) (assign u h) (cut (rawBook h)) (post h routes)) :
    Numbered t u p x z h routes := by
  have read (i : Nat) (mi : i∈(post h routes).axes) :
      Cache.raw x p.D i=(rawBook h).p i :=
    old.last.signed i (by rw [←r.tour.toLayout.axes];exact mi)
  refine ⟨pub,?_,?_⟩
  · intro i mi
    obtain ⟨hi,hg⟩:=mappedName r old.scene.size mi
    rw [prices.signed i hi hg]
    have e : Cache.raw y p.D ((assign u h).get i)=Cache.raw x p.D ((assign u h).get i) := by
      simp only [Cache.raw,Deck.value,m.value]
    rw [e,read _ hg]
    rfl
  intro i mi
  obtain ⟨hi,hg⟩:=mappedName r old.scene.size mi
  rw [←old.last.place.queue,prices.shown i hi hg]
  have e : Deck.value y (Cache.lower p.S ((assign u h).get i))=
      Deck.value x (Cache.lower p.S ((assign u h).get i)) := by simp only [Deck.value,m.value]
  rw [e,layer _ (old.scene.size _ hg),read _ hg]
  change -(_-_)=H (ledger (assign u h) (cut (rawBook h)) (rawBook h)) i
  rw [height_eq]
  change -(_ - _)=(rawBook h).p ((assign u h).get i)-PortChart.Exit.Reopen.Gauge.Spine.depths (reserve h.board) ((assign u h).get i)
  grind only

#print axioms mappedName
#print axioms number
end PortGauge.Trim.Pack
