import WordAuditSweepPatch
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

def flush (h:Mem b) (xs:List Nat) (i:Nat):=insert (insert h 30 xs.length i) 32 i 1

theorem append (a:Done u₀ h N xs) (p:Stack h path) (c:Small b 66) (mn:Small b N)
    (mi:Small b i) (mp:Small b xs.length):
    Done u₀ (flush h xs i) N (xs++[i]) ∧ Stack (flush h xs i) path:=by
  have f:Chrono.Frame h (insert h 30 xs.length i) 8 30:=Chrono.Frame.id.put _ _
  have g:Chrono.Frame (insert h 30 xs.length i) (flush h xs i) 8 32:=Chrono.Frame.id.put _ _
  refine ⟨⟨(a.patch.keep (d:=30) (by decide) (by decide) _ _).keep (by decide) (by decide) _ _,?_,?_⟩,
    (p.keep c (d:=30) (by decide) _ _).keep c (d:=32) (by decide) _ _⟩
  · intro t mt
    unfold flush
    rw [insert,read_put _ _ _ (c.down (by decide)) (c.down (by decide)) (mn.down (Nat.le_of_lt mt))
      _ _ _ (nat_fits (c.down (show 1≤66 by decide))),
      f.gr 8 (c.down (by decide)) 32 (c.down (by decide)) (by decide),a.seen _ mt]
    by_cases e:t=i
    · simp [bit,e]
    simp [bit,e]
  intro t k m
  rw [g.gr 8 (c.down (by decide)) 30 (c.down (by decide)) (by decide)]
  have le:t<xs.length+1:=by simpa using List.getElem?_eq_some_iff.mp m |>.choose
  unfold insert
  rw [read_put _ _ _ (c.down (by decide)) (c.down (by decide)) (mp.down (by omega))
    _ _ _ (nat_fits mi)]
  by_cases e:t=xs.length
  · subst t
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at m
    have z:i=k:=Option.some.inj m
    rw [ite_eq_left (by simp),z]
  have lt:t<xs.length:=by omega
  rw [List.getElem?_append_left lt] at m
  rw [ite_eq_right (by omega),a.row _ _ m]

theorem close (a:Done u₀ h N xs) (c:Small b 66) (mx:Small b xs.length):
    Patch u₀ (insert h 31 0 xs.length) ∧ Plan (insert h 31 0 xs.length) 0 xs:=by
  have f:Chrono.Frame h (insert h 31 0 xs.length) 8 31:=Chrono.Frame.id.put _ _
  refine ⟨a.patch.keep (by decide) (by decide) _ _,?_,?_⟩
  · unfold insert
    rw [read_put _ _ _ (c.down (by decide)) (c.down (by decide)) small_zero _ _ _ (nat_fits mx),
      ite_eq_left (by simp),Nat.zero_add]
  intro j k m
  rw [f.gr 8 (c.down (by decide)) 30 (c.down (by decide)) (by decide),Nat.zero_add,a.row _ _ m]

#print axioms append
#print axioms close
end WordAudit.Sweep.Forest
