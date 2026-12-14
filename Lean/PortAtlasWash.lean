import PortAtlasKeep

/-! The padding pass writes only previously vacant records. Even in
the largest possible rounding case they fit below the thirtieth bank
stride and the inherited controller and task remain unchanged. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (labels Trees Fixed)
open PortLaunch.Records (base)
open PortSeedPair (area Filled fixed)
open PortScanArena (Protected)
open PortRecordStart (Banks)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityPrice (Lex)
open PortRecordScale (width)
open PortRecordArena (Zone)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    {n R p m : Nat} {u : Input F P} {v : FiveScan.Task Nat Nat (Lex P) F}
    {xs ys : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

def count (prior : Request t price D x) :=
  (labelsOf prior true).length+(labelsOf prior false).length

abbrev zone (_prior : Request t price D x) :=
  area D.u.n (x.index 2) (base t D)

theorem filledProtect (f : Filled y z (zone prior) m) (wide : 128≤header t) :
    Protected t D.u (x.index 2) y z := by
  have up := PortScanArena.band D.u.n (x.index 2)
  unfold physical at up
  have lim := Filled.space (R:=x.index 2) (p:=PortLaunch.Records.base t D) D.positive
  change (zone prior).Q+12*2^(zone prior).d≤x.index 2+30*(64*D.u.n) at lim
  have lo : x.index 2≤(zone prior).Q := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨?_,fun i _=>congrFun f.field i,fun i _ _=>congrFun f.val i,f.res⟩
  intro i l _ e
  exact f.keep _ (by unfold fixed;omega) (by omega)

theorem keepAll (f : Filled y z (zone prior) (count prior))
    (wide : 128≤header t) (h : Seeded prior y trees) : Seeded prior z trees := by
  have low := (ready h.toReady).low
  have v := h.chart
  have ar := h.arena
  have g := filledProtect (prior:=prior) f wide
  have b := f.banks low h.heap
  have lo : x.index 2≤(zone prior).Q := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨⟨g.arena ar,
    v.protect ar g,b,(f.keep 27 (.inl (by decide)) (.inl (by omega))).trans h.first,
    by rw [f.keep 30 (.inl (by decide)) (.inl (by omega))];exact h.last⟩,
    f.board D.positive low h.board⟩

#print axioms keepAll
end PortAtlas

