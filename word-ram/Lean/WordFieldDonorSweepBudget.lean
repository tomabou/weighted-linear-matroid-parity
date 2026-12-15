import WordFieldDonorSweepFold

/-! Charge the stationary contact traversal after individual physical
visits have been linked. The old-key visit can be billed by the same
nonnegative envelope. The end result has the exact complete archive. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain)
open PortChart.Exit.Reopen.Gauge.Device (tariff)
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8400
set_option maxHeartbeats 2100000

def sweepCharge {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (n c deg loader len j : Nat) :=
  loader+tariff a n c deg j+extraTouch n len

theorem separate {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (n c deg loader : Nat)
    (ls : List (Nat×Nat)) :
    (ls.map (fun e=>sweepCharge a n c deg loader e.1 e.2)).sum =
      ls.length*loader+((ls.map Prod.snd).map (tariff a n c deg)).sum+
        ((ls.map Prod.fst).map (extraTouch n)).sum := by
  induction ls with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,ih,Nat.add_mul,Nat.one_mul]
    unfold sweepCharge
    omega

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f N n l c₀ deg loader exitFee r : Nat}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop}
  {OUT : List Nat→FiveStore.Store F→Machine b f→Prop}
  {xs : List Nat} {S : FiveStore.Store F} {M : Machine b f} {k : Nat}

theorem Visits.billed {a : Recipe .rect (2*l) (4*l+1)}
    (v : Visits C I prog c N n ON OUT (sweepCharge a n c₀ deg loader) exitFee)
    (check : Chain M.file.main N c xs k) (on : ON xs k S M)
    (positive : 0<n) (startWidth : FiveStore.width S≤width n) (cuts : k≤physical n)
    (rect : StencilRepeat.fee a (physical n)≤r*(n*n)) :
    ∃ (ys : List Nat) (T : FiveStore.Store F) (Y : Machine b f) (p : Nat),
      Run C I prog M (.step Y) p ∧ Chain Y.file.main N c ys 0 ∧ OUT ys T Y ∧
      KeepArchive M.file Y.file ∧
      p≤exitFee+k*loader+
        PortAdaptive.factor c₀ deg n*((532480+129*r)*(n*n*width n))+
        (19+617*physical n)*physical n := by
  obtain ⟨ys,T,Y,ls,p,run,archive,out,keep,len,valid,credit,fee⟩:=v.fold check on
  have card : ls.length≤physical n := len ▸ cuts
  have sn : (ls.map Prod.snd).length≤physical n := by simpa using card
  have rn := rankPhase (c:=c₀) a positive deg (ls.map Prod.snd) credit startWidth sn rect
  have no : (ls.map Prod.fst).length≤physical n := by simpa using card
  have each : ∀ j∈ls.map Prod.fst,j≤physical n := by
    intro j hj
    obtain ⟨x,mem,rfl⟩:=List.mem_map.mp hj
    exact valid x mem
  have e := ordinaryExtras no each
  rw [separate,len] at fee
  exact ⟨ys,T,Y,p,run,archive,out,keep,by omega⟩

#print axioms Visits.billed
end WordRAM.FieldCPU.DonorScan
