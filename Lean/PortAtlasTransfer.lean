import PortAtlasReach

/-! Transport the certified search, record inverse words, full register
ABI and every frozen tree past the static lane initialization. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine
open PortChart hiding physical
open PortRecordBank (labels Trees Fixed)
open PortLaunch.Records (base)
open PortSeedPair (Frozen sameBanks)
open PortScanArena (order Protected)
open PortRecordStart (Banks Issued)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityPrice (Lex)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    {n R p : Nat} {u : Input F P} {v : FiveScan.Task Nat Nat (Lex P) F}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

theorem preserve (h : Ready prior y trees) (wide : 128≤header t)
    (f : Frozen D.u.n (x.index 2) y z) : Ready prior z trees := by
  have g := f.protectedAt (u:=D.u) wide
  have low := (ready h).low
  have v := h.chart
  have ar := h.arena
  refine ⟨g.arena ar,
    v.protect ar g,sameBanks f low h.heap,(f.lock low 27 (.inl (by decide))).trans h.first,
    by rw [f.lock low 30 (.inl (by decide))];exact h.last⟩

#print axioms preserve
end PortAtlas

