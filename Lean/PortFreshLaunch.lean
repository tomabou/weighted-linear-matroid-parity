import PortFreshSorted
import PortRawPath
import PortLaunchArmed

/-! No independent metadata initialization or proof-only roster at the
first mixed desk. Compact → roster → free queue, with one fixed program
and the same shot, ledger, input chart and dual-price bank. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


open PortLaunch (Sorted desk)
open PortPivot (phase2)
open PortRoster.Merge (Raw orderBound)
open PortOuterDebit (record)
open ForestLine.Executable (Shelf)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P}

def boot (t : Table) := PortRoster.Merge.cmd t ;;ₚ program t

structure Opened (t : Table) (D : Job F P) (z : Ctrl F P) : Prop where
  sorted : Sorted t D z
  chart : PortRawPath.Resident t D.u D.d
    (initialLabels D.u (phase2 D.u D.d).B)
    (desk D.u D.sc t z).shelf.rows (desk D.u D.sc t z).shelf.cols sorted.log
    (FiveStore.initial (phase2 D.u D.d).M) z
    (PortRoster.initial (phase2 D.u D.d).B (phase2 D.u D.d).N)
  loaded : Loaded t D.u record sorted.sample.s z
    (queue D.N (lines D.u.m D.u.n) (desk D.u D.sc t z).shelf.axes)

theorem supply (a : Sorted t D z) :
    PortRoster.Shows D.N (PortRoster.initial (phase2 D.u D.d).B (phase2 D.u D.d).N)
      false (desk D.u D.sc t z).shelf.rows (desk D.u D.sc t z).shelf.cols := by
  have disj (i : Nat) := Shelf.noCross (r:=i) a.valid.sparse
  rw [a.panel] at disj ⊢
  simp only [Shelf.rows,Shelf.cols,List.append_nil] at disj ⊢
  exact PortRoster.full _ (fun _ i j=>disj _ i j)

theorem startStock (a : Sorted t D z) :
    PortFreshLog.Stock D.N (lines D.u.m D.u.n) record a.sample.s
      (queue D.N (lines D.u.m D.u.n) (desk D.u D.sc t z).shelf.axes) := by
  have p : (List.range (PortController.span D.u)).Perm (desk D.u D.sc t z).shelf.axes := by
    rw [a.panel]
    simpa only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil] using PortLaunch.partition D
  refine PortFreshLog.launch _ D.legal.1 D.legal.2.1 (PortOuterDebit.valid _) ?_ ?_ rfl
  · rw [←p.length_eq,List.length_range]
    have e := D.even
    unfold PortController.span lines Input.n
    omega
  exact fun _ m=>Nat.lt_of_lt_of_le (List.mem_range.mp (p.mem_iff.mpr m)) D.dim

theorem bootRun (ht : D.header=header t) (h : Sorted t D x)
    (p : Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) x) :
    ∃ z, Runs D.sc D.u (boot t) x z (12800*D.u.n) ∧ Opened t D z := by
  obtain ⟨y,b,f,lay,enc,a⟩ := PortRoster.launchRun ht h
  have mem := firstRoom ht a.archive.metadata a.fresh.live.dim a.fresh.base
  obtain ⟨z,c,g,stored⟩ := run D.sc mem (supply a) enc
  have k := g.sorted mem a
  have hi := g.space mem
  have pos := D.positive
  have axes : (desk D.u D.sc t y).shelf.axes=(desk D.u D.sc t z).shelf.axes := by
    rw [a.panel,k.panel]
  change Stored t D.u z (queue D.N _ (desk D.u D.sc t y).shelf.axes) at stored
  rw [axes] at stored
  refine ⟨z,(b.seq c).mono (by unfold physical;omega),k,
    ⟨⟨g.tracks (f.frame.tracks p),k.archive.metadata,Nat.le_trans (Nat.le_add_right _ _) hi.room⟩,
      k.start.buffer,?_,k.empty,hi.toLayout,g.encoded enc,supply k⟩,hi,stored,startStock k⟩
  rfl

#print axioms supply
#print axioms startStock
#print axioms bootRun
end PortFreshBank
