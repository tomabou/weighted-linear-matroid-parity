import PortFenceFour
import PortRecordStocks

/-! Stable axis identity together with exact immutable read sets. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
set_option maxHeartbeats 1500000
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key
open PortRecordScale (Source ptr)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanTariff (packet)
open FiveScanIndex (Tree items)
open FiveScan (Task)
open ParityPrice (Lex)
open PortDeadlineMerge (key)
open FiveScanFast (Stock axis)
open PortRecordBank
variable {F P : Type} {n : Nat} {x : Ctrl F P}
  [LE P] [DecidableLE P] [Std.IsLinearOrder P] [IntModule P]
  [Field F] [DecidableEq F] {sc : Scalars P} {u : Input F P}

theorem fenced (T : Table) (z : Task Nat Nat (Lex P) F)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈z.xs, fr (ptr x i))
    (a : Source x n 27 28 (labels z true true)) (b : Source x n 29 30 (labels z true false))
    (c : Source x n 31 32 (labels z false true)) (d : Source x n 33 34 (labels z false false))
    (blocks : ∀ i∈z.xs, x.index (point (x.index 23) i)=z.g.block i+1)
    (auth : ∀ i∈z.xs, key x (point (x.index 23) i)=z.g.h i) :
    ∃ y, ∃ t : Trees, Runs sc u batch x y (12*physical n*packet T n) ∧
      Frame (x.index 97) (x.index 97+24*physical n) x y ∧
      y.index 97=x.index 97+24*physical n ∧
      ∀ r s, Actual y n (start (x.index 97) n r s) (x.index 23) z r s (t r s) ∧
        Safe fr (top (start (x.index 97) n r s) n-4) (tag (x.index 23) z) y.index (t r s)
          (y.index (top (start (x.index 97) n r s) n-1)) := by
  obtain ⟨y,t,h,e,f,v⟩ := batchSafe (sc:=sc) (u:=u) (L:=labels z) T
    upper (fun _ _ i m => tags i (ofLabels m))
    (prepare a (by decide) (by decide) blocks) (prepare b (by decide) (by decide) blocks)
    (prepare c (by decide) (by decide) blocks) (prepare d (by decide) (by decide) blocks)
  refine ⟨y,t,h,e,f,fun r s => ⟨?_,(v r s).safe⟩⟩
  cases r <;> cases s
  · exact actual (v _ _).toStable d e.toFixed auth
  · exact actual (v _ _).toStable c e.toFixed auth
  · exact actual (v _ _).toStable b e.toFixed auth
  · exact actual (v _ _).toStable a e.toFixed auth

#print axioms fenced

end PortFence
