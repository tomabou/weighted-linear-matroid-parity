import PortPackNumber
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


def cmd (t : Table) := line t ;;ₚ quote t
def fee (t : Table) (n : Nat) :=
  (StencilPivotBuild.price t+1106)*(physical n*(physical n*FiveBound.width n))

theorem feeBound (t : Table) (pos : 0<n) : lineFee t n+quoteFee (physical n)≤fee t n := by
  have cap:=Nat.mul_le_mul_left (physical n)
    (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos))
  unfold lineFee fee Reroll.cost scale cardFee quoteFee
  rw [Nat.mul_assoc 260,Nat.mul_assoc 180,Nat.mul_assoc 150,Nat.add_mul,Nat.add_mul]
  omega

theorem run (legal : u.Legal) (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s)
    (layer : PortShadow.Layer (physical u.n) p.S p.D h x)
    (room : Backup.room (physical u.n) p (h.board.old++h.board.new).length)
    (before : p.U+2*physical u.n≤p.old) (after : p.old+2*physical u.n≤p.B) :
    ∃z,Runs sc u (cmd t) x z (fee t u.n) ∧ Numbered t u p x z h routes := by
  obtain ⟨y,q₀,k⟩:=lineRun legal r old room
  have e:=old.last.place
  have layout:=e.order
  have wide:=Reroll.controlFloor t u.n
  have w : 49≤p.T := by omega
  obtain ⟨ctrl,d⟩:=k.ctrl (h:=h) legal e old.last.room old.last.ctrl old.last.old
  obtain ⟨_,_,_,dim,hn⟩:=Reroll.dimensions k.live
  have pos : 0<physical u.n := by unfold physical;omega
  obtain ⟨z,p₀,f⟩:=quoteRun sc ctrl d dim pos w before e.oldPaid (by have:=e.safe;omega)
    k.back old.scene.size
  have out:=publish k f w (by omega) (by omega) (by omega) before after ctrl d
  exact ⟨z,(q₀.seq p₀).mono (feeBound t hn),number r old layer k f out⟩

theorem dualRun (legal : u.Legal) (r : h.Restart sc u routes)
    (old : PortShadow.Dual t u q h p routes x s) (region : Yard.Fenced t u R h.board p) :
    ∃z,Runs sc u (cmd t) x z (fee t u.n) ∧ Numbered t u p x z h routes := by
  have lo : p.U+2*physical u.n≤control t u.n := by
    rw [region.place.queue];exact (Reroll.orderBound legal t).2.1
  have room:=region.low
  have shadow:=region.shadow
  exact run legal r old.closed old.layer region.backup (by omega) shadow.2

#print axioms feeBound
#print axioms run
#print axioms dualRun
end PortGauge.Trim.Pack
