import PortPackCommit
import PortSeatReady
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


open PortBatchArchive (Banks)
open PortFreshBank (top Space)
open PortScanArena (Arena)

theorem Numbered.banks (m : Numbered t u p x y h routes) (legal : u.Legal)
    (old : Closed t u q h p routes x s) :
    Banks t u q (initialLabels u h.board.B') y := by
  have up:=m.growth
  have e:=old.last.place
  have z:=e.order
  have ui:=e.queue
  have lim:=old.last.room
  have f:=Reroll.orderBound legal t
  have v : positions t u=p.U+2*physical u.n := by rw [ui];rfl
  refine Polish.bankMove old.banks ?_ (by omega)
  intro i l r a₀
  exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Numbered.space (m : Numbered t u p x y h routes) (legal : u.Legal)
    (old : Closed t u q h p routes x s) (even : u.m%2=0) :
    Space t u y := by
  have bank:=m.banks legal old
  have up:=m.growth
  have lim:=old.last.room
  have e:=old.last.place
  have ord:=e.order
  have head:=Reroll.orderBound legal t
  have small : ParityPriceDigits.count u≤64*u.n := by
    have r:=legal.2.1
    unfold ParityPriceDigits.count
    unfold Input.n at r ⊢
    omega
  refine ⟨⟨m.live.live.dim,bank.manifest.pairs,small,by omega⟩,bank.manifest.rank,?_,even,legal.1,legal.2.1⟩
  suffices PortFreshBank.top t u≤control t u.n+16 by omega
  have r:=legal.2.1
  rw [PortFreshBank.top,PortFreshBank.base,PortFreshBank.available u even,Reroll.controlEq,
    extent,positions,queueBase,PortChart.flags,archive,physical]
  unfold ParityPriceDigits.count
  unfold Input.n at r ⊢
  omega

theorem Numbered.arena (m : Numbered t u p x y h routes)
    (f : Yard.Fenced t u R h.board p) (ar : Arena t u R x) :
    Arena t u R y := by
  have e:=f.place
  have low:=PortScanArena.below t u
  have start:=f.fixed
  have z:=e.order
  have u₀:=e.queue
  have a₀ : Deck.key t u.n≤PortFreshBank.top t u:=low.2.2.2
  have b₀ : queueBase t u+2*physical u.n≤PortFreshBank.top t u := by
    have :=PortFreshBank.before t u
    have v : positions t u=queueBase t u+2*physical u.n := rfl
    unfold PortFreshBank.top;omega
  have h₀:=ar.above;have h₁:=ar.safe
  have grow:=m.growth
  have hi:=f.upper
  have same (i : Nat) (lt : PortFreshBank.top t u≤i) (gt : i<R) : y.index i=x.index i :=
    m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨ar.above,by omega,(same _ (by omega) (by omega)).trans ar.first,
    (same _ (by omega) (by omega)).trans ar.last⟩

theorem Numbered.rank (m : Numbered t u p x y h routes) (legal : u.Legal)
    (r : h.Restart sc u routes) (old : Closed t u q h p routes x s) :
    PortSeat.Rank t u p y (desk u h routes).shelf := by
  have e:=old.last.place
  have ord:=e.order
  have f:=Reroll.orderBound legal t
  have lay:=r.tour.toLayout
  have names : Indexed (span u) (post h routes) (rawBook h) :=
    Indexed.station r.present.base r.present.even
  have rows : (post h routes).rows=(rack h.board).rows := by
    rw [ForestLine.Executable.Shelf.rows,lay.realB,lay.spareD];rfl
  have cols : (post h routes).cols=(rack h.board).cols := by
    rw [ForestLine.Executable.Shelf.cols,lay.realN,lay.spareE];rfl
  refine ⟨(m.space legal old r.present.even).toLayout,m.live.live.factors.dim,m.ctrl,?_,?_,?_,
    m.raw,fun _ mi=>(mappedName r old.scene.size mi).1,names.compressed.disjoint⟩
  · change extent t u+64*u.n≤p.X;omega
  · change p.Y=p.X+(chart (assign u h) (post h routes)).rows.length
    rw [names.preserves.rows,List.length_map,rows,e.split]
  change p.V=p.Y+(chart (assign u h) (post h routes)).cols.length
  rw [names.preserves.cols,List.length_map,cols,e.close]

#print axioms Numbered.banks
#print axioms Numbered.space
#print axioms Numbered.arena
#print axioms Numbered.rank
end PortGauge.Trim.Pack
