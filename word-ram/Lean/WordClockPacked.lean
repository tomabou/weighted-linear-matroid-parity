import WordFieldMetadata
import WordClockHeapService
/-! Bridge bounded native segments to the ordinary Driver's unchanged
field tariff. Reads that were actually executed by the host segment are
deducted from the read allowance and paid at exactly the same inspect
price. No second read allowance, no new control constructor. -/
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads bill₀ : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





def PackedDriver (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (weights:Ix b→Word b) (prog:List Code) (post:Machine b f→Prop)
    (S:FiveStore.Store F) (es:List (Op F)) (j:Nat)
    (s:Machine b f) (reads bill₀:Nat) :=
  ∃ deferred, deferred≤reads ∧
    Driver a C u weights prog post S es j s deferred (bill₀+(reads-deferred)*inspect a u.n)

variable {post answer:Machine b f→Prop} {d h:Nat}

theorem Driver.packed (exec:Driver a C u weights prog post S es j s reads bill₀) :
    PackedDriver a C u weights prog post S es j s reads bill₀ := by
  exact ⟨reads,Nat.le_refl _,by simpa using exec⟩

theorem Repair.Part.packed
    (exec:Repair.Part a C u weights prog S s answer d h)
    (next:∀ t,answer t → PackedDriver a C u weights prog post S es j t reads bill₀) :
    PackedDriver a C u weights prog post S es j s (d+reads) (h+bill₀) := by
  obtain ⟨t,p,run,land,fee⟩:=exec
  obtain ⟨z,ok,res⟩:=next t land
  refine ⟨z,by omega,.pad (Nat.le_refl _) ?_ (.host run res)⟩
  rw [show d+reads-z=d+(reads-z) by omega,Nat.add_mul];omega

theorem PackedDriver.run (sc:Scalars P)
    (trace:PackedDriver a C u weights prog post S es j s reads bill₀) :
    ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ post t ∧
      p≤bill₀+receipt a u.n es j reads+FiveStoreBudget.adds es*prep a u.n := by
  obtain ⟨z,ok,driver⟩:=trace
  obtain ⟨t,p,run,live,cost⟩:=driver.run sc
  refine ⟨t,p,run,live,?_⟩
  rw [Nat.sub_mul] at cost
  have used:=Nat.mul_le_mul_right (inspect a u.n) ok
  unfold inspect at used cost
  unfold receipt at cost ⊢
  omega

theorem PackedDriver.prepaid {t:Machine b f} (lead:Run C (env C u weights) prog s (.step t) h)
    (later:PackedDriver a C u weights prog post S es j t reads bill₀) :
    PackedDriver a C u weights prog post S es j s reads (h+bill₀) := by
  obtain ⟨defer,ok,go⟩:=later
  exact ⟨defer,ok,by rw [Nat.add_assoc];exact Driver.host lead go⟩

#print axioms Repair.Part.packed
#print axioms PackedDriver.run
end WordRAM.FieldCPU
