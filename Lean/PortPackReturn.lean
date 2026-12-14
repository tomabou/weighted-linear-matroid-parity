import PortPackShelf
import PortShadowDispatch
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


open PortScanArena (Arena)
open Yard (Fenced vault)


theorem Numbered.relocate (m : Numbered t u p x y h routes) (pc : Nat) :
    Numbered t u p x (jump y pc) h routes := by
  let c:=m.ctrl
  have stamp : Stamped (jump y pc) (physical u.n) (rawBook h) (assign u h)
      (cut (rawBook h)) p.B (p.X+physical u.n) p.R (rawBook h).cs.reverse :=
    m.stamps.move (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  exact ⟨⟨⟨m.direct,m.back⟩,m.live,rawMove m.raw (fun _ _ _=>rfl),stamp,m.spare,
    m.growth,m.keep,m.value,m.result,
    ⟨c.start,c.stop,c.old,c.mask,c.rows,c.cols,c.boundary,c.labels,
      c.colLabels,c.endLabels,c.signed,c.cache,c.queue⟩,m.old⟩,m.signed,m.prices⟩

theorem numbered (legal : u.Legal) (r : h.Restart sc u routes)
    (old : PortShadow.Dual t u q h p routes x s) (region : Yard.Fenced t u R h.board p)
    (ar : Arena t u R x) (n : Numbered t u p x y h routes) :
    PortSeat.Rank t u p y (desk u h routes).shelf ∧ PortFreshBank.Space t u y ∧
      Arena t u R y ∧
      (∀ k∈(book u h).cs,grand u+k<physical u.n) ∧
      p.E=p.B+7*(book u h).cs.length ∧ y.index 5=FiveBound.width u.n ∧
      y.index (control t u.n+17)=x.index (control t u.n+17) ∧
      (∀i,vault u.n R≤i→i<vault u.n R+16*(physical u.n*physical u.n)→y.index i=x.index i) ∧
      (∀i,p.A≤i→i<p.A+physical u.n→y.index i=x.index i) :=
  ⟨n.rank legal r old.closed,n.space legal old.closed r.present.even,n.arena region ar,
    fun _ k=>ownerBound r old.closed k,n.finish region,n.inner,n.bands legal region ar⟩

#print axioms Numbered.relocate
#print axioms numbered
end PortGauge.Trim.Pack
