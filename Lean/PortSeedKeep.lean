import PortSeedStart

/-! The entire populated seed image is invariant under register-only preparation. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

set_option linter.unusedSectionVars false in
theorem Board.next {n R p : Nat} {xs ys : List Nat} (h : Board y n R p xs ys)
    (l : 101≤R) (k : ∀ i,100≤i → z.index i=y.index i) : Board z n R p xs ys := by
  obtain ⟨lo,b,c,_⟩ := h.cache.sep.levels
  have tails : (fun d r => z.index (cell R n d r))=(fun d r => y.index (cell R n d r)) :=
    funext fun d => funext fun r => k _ (cellHigh (n:=n) l d r)
  refine ⟨h.cache.next (fun _ a _=>k _ a),?_,h.capacity,h.bound⟩
  rw [tails]
  exact ⟨h.seeded.left.copy (fun _ a _=>k _ (by omega)),
    h.seeded.right.copy (fun _ a _=>k _ (by omega))⟩

theorem Seeded.next (h : Seeded prior y trees) (wide : 128≤header t)
    (keep : ∀ i,i<58 ∨ 97≤i → z.index i=y.index i)
    (val : z.value=y.value) (field : z.field=y.field) (res : z.result=y.result) :
    Seeded prior z trees :=
  ⟨preserve h.toReady wide ⟨fun i a _=>keep i a,val,field,res⟩,
    h.board.next (ready h.toReady).low (fun _ a=>keep _ (by omega))⟩

#print axioms Board.next
#print axioms Seeded.next

end PortSeedPair
