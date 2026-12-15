import WordAuditSweepPop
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

theorem drain (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w) (pre:Prefix s xs)
    (p:Stored A H N r xs (i::path)) (pending:Pending s r xs (i::path))
    (done:rooted s xs i):
    ∃J ys,passage C I prog ctrl X (pc+14) H (pc+21) J ((path.length+1)*downRate) ∧
      Stored A J N r ys [] ∧ Prefix s ys ∧ xs⊆ys ∧ r∈ys ∧ ys.length=xs.length+(path.length+1):=by
  have sz:=siteRoom loc
  have br:Node prog (pc+19) (.branch (.reg .dig) .zero (pc+21)):=
    loc.line 19 (show 19<24 by decide)
  have jump:Node prog (pc+20) (.branch .zero .zero (pc+14)):=
    loc.line 20 (show 20<24 by decide)
  induction path generalizing H i xs with
  | nil=>
    have slot:=pending.extent a pre info.size
    have m:=(pending.chain.valid a).1 List.mem_cons_self
    have take:=pre.extend m (List.disjoint_cons_left.mp pending.fresh).1 done
    obtain ⟨p₁,z⟩:=pop (ctrl:=ctrl) (X:=X) C I loc p (info.size _ m)
      (by simp only [List.length_cons,List.length_nil] at slot;omega)
    have yes:passage C I prog ctrl X (pc+19) (dropped H xs [] i) (pc+21) (dropped H xs [] i) 6:=
      splitAt (sz.down (by omega)) br (Reads.reg z.regs.top) (ite_eq_left (by decide))
    have eq:r=i:=by cases pending.chain;rfl
    refine ⟨_,_,(p₁.trans yes).le ?_,z,take, fun _ h=>List.mem_append_left _ h,
      List.mem_append_right _ (List.mem_singleton.mpr eq),?_⟩
    · rw [List.length_nil,Nat.zero_add,Nat.one_mul];unfold downRate;omega
    rw [List.length_append,List.length_singleton,List.length_nil]
  | cons j rest ih=>
    have slot:=pending.extent a pre info.size
    have m:=(pending.chain.valid a).1 List.mem_cons_self
    have take:=pre.extend m (List.disjoint_cons_left.mp pending.fresh).1 done
    obtain ⟨p₁,z⟩:=pop (ctrl:=ctrl) (X:=X) C I loc p (info.size _ m)
      (by rw [List.length_cons] at slot;omega)
    let J:=dropped H xs (j::rest) i
    have next:passage C I prog ctrl X (pc+19) J (pc+20) J 6:=
      splitAt (sz.down (by omega)) br (Reads.reg z.regs.top)
        (ite_eq_right (by rw [List.length_cons];omega))
    have down:passage C I prog ctrl X (pc+20) J (pc+14) J 6:=hop (sz.down (by omega)) jump
    obtain ⟨tail,ready⟩:=pending.tail a
    obtain ⟨U,ys,run,result,ok,sub,mem,bill⟩:=ih take z tail ready
    refine ⟨U,ys,((p₁.trans (next.trans down)).trans run).le ?_,result,ok,
      fun _ h=>sub (List.mem_append_left _ h),mem,?_⟩
    · rw [List.length_cons,Nat.succ_mul (rest.length+1) downRate]
      unfold downRate;omega
    rw [List.length_append,List.length_singleton] at bill
    rw [List.length_cons];omega

#print axioms drain
end WordAudit.Sweep.Forest
