import WordAuditSweepClimb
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

local notation "o" => (Expr.reg Reg.old)
variable {A:File b}

theorem ascend (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w) (prefix₀:Prefix s xs)
    (p:Stored A H N r xs path) (pending:Pending s r xs (i::path))
    (read:atReg H.env .old i):
    ∃J t,∃ys:List Nat,passage C I prog ctrl X (pc+9) H (pc+14) J
      ((ys.length+1-path.length)*upRate) ∧ Stored A J N r xs (t::ys) ∧
      Pending s r xs (t::ys) ∧ rooted s xs t ∧ path.length≤ys.length:=by
  suffices aux:∀fuel:Nat,N≤path.length+fuel→
    ∃J t,∃ys:List Nat,passage C I prog ctrl X (pc+9) H (pc+14) J
      ((ys.length+1-path.length)*upRate) ∧ Stored A J N r xs (t::ys) ∧
      Pending s r xs (t::ys) ∧ rooted s xs t ∧ path.length≤ys.length from aux N (by omega)
  intro fuel
  induction fuel generalizing H path i with
  | zero=>
    have lo:=pending.extent a prefix₀ info.size
    rw [List.length_cons] at lo
    intro;omega
  | succ k ih=>
    intro bound
    have lo:=pending.extent a prefix₀ info.size
    rw [List.length_cons] at lo
    obtain ⟨step,st,atI⟩:=up (X:=X) (ctrl:=ctrl) C I loc p read
      (p.regs.dim.small.down (by omega))
    obtain ⟨U,n,run,branch⟩:=choose (X:=X) (ctrl:=ctrl) C I loc info a ⟨st,atI,pending⟩
    have here:= (step.trans run).le (show 93+(upRate-93)≤upRate by unfold upRate;omega)
    cases branch with
    | endAt cur done=>
      refine ⟨_,_,_,?_,cur,pending,done,Nat.le_refl _⟩
      simpa only [show path.length+1-path.length=1 by omega,Nat.one_mul] using here
    | @rising j cur old edge no=>
      have more:Pending s r xs (j::i::path):=
        ⟨.up pending.chain edge,List.disjoint_cons_left.mpr ⟨no,pending.fresh⟩⟩
      obtain ⟨Y,t,z,emit,last,next,done,le⟩:=ih cur more old (by rw [List.length_cons];omega)
      rw [List.length_cons] at le emit
      refine ⟨Y,t,z,(here.trans emit).le ?_,last,next,done,by omega⟩
      rw [show z.length+1-path.length=1+(z.length+1-(path.length+1)) by omega,
        Nat.add_mul,Nat.one_mul]

#print axioms ascend
end WordAudit.Sweep.Forest
