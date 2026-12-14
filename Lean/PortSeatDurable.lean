import PortSeatStable
/-! Commit the chronological replay to the future persistent route bank. Card records are modified in offset 1 only. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)

theorem ledgerSize (a b : Alias) (h : Harvest F P) :
    (ledger a b (reserve h.board)).cs.length=(h.board.old++h.board.new).length := by
  change ((h.board.old++h.board.new).reverse.map b.put).length=_
  rw [List.length_map,List.length_reverse]

theorem Archive.pin (d : Archive t u R h p₀ a₀ b₀ routes x)
    (near : Near u.n R p₀)
    (g : Generated x y u.n R p₀ (ledger a₀ b₀ (reserve h.board)) (paths a₀ b₀ (nextRoutes h routes))) :
    Pinned y (physical u.n) p₀.E p₀.B (ledger a₀ b₀ (reserve h.board)).cs.reverse := by
  have l:=near.protect
  have q:=near.endScratch
  have s:=near.aliasing
  have e:=near.afterCards
  have r:=near.afterRaw
  change Pinned _ _ _ _ ((reserve h.board).cs.map b₀.put).reverse
  rw [←List.map_reverse]
  refine pinned d.headers (by omega) ?_ ?_
  · rw [List.length_reverse]
    change p₀.B+7*(h.board.old++h.board.new).reverse.length=p₀.E
    rw [List.length_reverse,d.fence.place.endAt]
  intro i _
  exact g.keep _ (by omega) (by omega) (by omega)

theorem Archive.migrateRun (d : Archive t u R h p₀ a₀ b₀ routes x)
    (sp : Space t u x) (ar : Arena t u R x) (inner : x.index 5=width u.n)
    (sc : Scalars P) (wide : 128≤header t) (v : Vault sc u (rack h.board) (reserve h.board)) :
    ∃y,Runs sc u (migrate t) x y (migrateFee u.n) ∧
      Durable x y u.n R p₀ (ledger a₀ b₀ (reserve h.board)) (paths a₀ b₀ (nextRoutes h routes)) := by
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have p:=yards d.fence wide pos
  obtain ⟨z,g,k,c⟩:=d.lock sp ar inner sc wide v
  let w:=ledger a₀ b₀ (reserve h.board)
  have first : LinkedStripes z (physical u.n) (strips p₀.T (physical u.n)) p₀.B w.cs.reverse.length := by
    rw [List.length_reverse];exact k.pointer
  have e : w.cs.reverse.length=(h.board.old++h.board.new).length := by
    rw [List.length_reverse];exact ledgerSize _ _ _
  have L := p.low
  have t₁:=p.endStrips
  have t₂:=p.endScratch
  have t₃:=p.aliasing
  have t₄:=p.gap
  have l : R+560*physical u.n≤depot u.n R:=Nat.le_trans p.free (Nat.le_add_right _ _)
  have m:=Nat.mul_le_mul_left (physical u.n) d.few
  have a : depot u.n R+physical u.n*w.cs.reverse.length≤strips p₀.T (physical u.n) := by rw [e];omega
  have b : strips p₀.T (physical u.n)+physical u.n*w.cs.reverse.length≤p₀.B:=by rw [e];omega
  have nd : p₀.B+7*w.cs.reverse.length=p₀.E := by rw [e,d.fence.place.endAt]
  obtain ⟨y,r,f,h₁,h₂⟩:=publishRun sc u c k.faces (d.pin p k) first (by omega) (by omega) a b nd
  have count:=d.few
  rw [←e] at count
  have price:=Nat.mul_le_mul_right (physical u.n*11+26) count
  rw [List.length_reverse] at h₁
  refine ⟨y,(g.seq r).mono ?_,k.relocate f (by omega) a (by omega),h₁,h₂⟩
  unfold migrateFee
  exact Nat.add_le_add_left (Nat.add_le_add_right price _) _

#print axioms ledgerSize
#print axioms Archive.pin
#print axioms Archive.migrateRun

end PortSeat
