import WordFieldRestartCount
import WordGiftBank

namespace WordRAM.FieldCPU.Restart.Count
open Lean.Grind WordRAM Native Ordinary ParityCode RollKernel
open RollCode (Tape pack)
open PortBill (physical)
open WordRAM.Native.Consult.Track.Flow (Hold Ask)
open WordRAM.Native.Consult.Track.Flow.Bank (Plan series price fill)
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono.Tint (Reads)
open WordRAM.Native.Probe (Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

def rowCmd : WordRAM.Native.Consult.Track.Flow.Bank.Cmd := ⟨20,false,.reg .ti⟩
def axisCmd : WordRAM.Native.Consult.Track.Flow.Bank.Cmd := ⟨21,false,.reg .tj⟩
def targets := [rowCmd,axisCmd]

def resultAt (r k : Nat) (i : Nat) := if i=20 then r else k

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {X : Tape F} {x : Ctrl F P} {S : FiveStore.Store F}
  {b f l n r k p D : Nat} {C : Codec F f} {I : InputROM b f} {H : File b} {prog : List Code}
  {a : Recipe .rect (2*l) (4*l+1)}

theorem publishPlan (cfg : Const H.env) (rows : atReg H.env .ti r) (axis : atReg H.env .tj k)
    (rN : r≤physical u.n) (kN : k≤physical u.n) (span : physical u.n≤n) :
    Plan H D (physical u.n) n (resultAt r k) targets := by
  refine ⟨by simp [targets,rowCmd,axisCmd,WordRAM.Native.Consult.Track.Flow.Bank.Safe],?_⟩
  intro t ht
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · refine ⟨cfg.space.down (by decide),?_,by simp [WordRAM.Native.Consult.Track.Flow.Bank.source,rowCmd,resultAt],
      by simpa [WordRAM.Native.Consult.Track.Flow.Bank.source,rowCmd,resultAt] using rN,
      by simpa [rowCmd,resultAt] using Nat.le_trans rN span⟩
    intro G hold
    apply Reads.reg
    unfold atReg
    rw [hold.same .ti (by decide)]
    exact rows
  refine ⟨cfg.space.down (by decide),?_,by simp [WordRAM.Native.Consult.Track.Flow.Bank.source,axisCmd,resultAt],
    by simpa [WordRAM.Native.Consult.Track.Flow.Bank.source,axisCmd,resultAt] using kN,
    by simpa [axisCmd,resultAt] using Nat.le_trans kN span⟩
  intro G hold
  apply Reads.reg
  unfold atReg
  rw [hold.same .tj (by decide)]
  exact axis

theorem ordinary (C : Codec F f) (I : InputROM b f) (site : Lines b p (series targets p) prog)
    (cfg : Const H.env) (rows : atReg H.env .ti r) (axis : atReg H.env .tj k)
    (rN : r≤physical u.n) (kN : k≤physical u.n) (span : physical u.n≤n)
    (st : FieldCPU.Start prog u (pack x X p) n)
    (buf : StencilRelink.Buffer a.tab S (physical u.n) (FiveBound.width u.n) D X)
    (pc : p+15≤n) (space : Small b n) :
    ∃Y J q,Run C I prog (FieldCPU.state C H (pack x X p))
      (.step (FieldCPU.state C J (pack x Y (p+15)))) q ∧ q≤price targets (physical u.n) ∧
      Y.ix 20=r ∧ Y.ix 21=k ∧ Y.mem=X.mem ∧
      (∀i,i≠20→i≠21→Y.ix i=X.ix i) ∧ Hold H J ∧
      FieldCPU.Start prog u (pack x Y (p+15)) n ∧
      StencilRelink.Buffer a.tab S (physical u.n) (FiveBound.width u.n) D Y := by
  have plan : Plan H (X.ix 16) (physical u.n) n (resultAt r k) targets :=
    publishPlan cfg rows axis rN kN span
  have slots : ∀d∈targets,10≤d.dst∧d.dst<27 := by
    intro d h
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide
  obtain ⟨Y,J,q,run,bill,hold,st',bf,mem,same,written⟩:=
    WordRAM.Native.Consult.Track.Flow.Bank.fill (a:=a) C I site plan cfg slots rfl st buf pc space
  have rows20 : Y.ix 20=r := written rowCmd (List.mem_cons_self ..)
  have all21 : Y.ix 21=k := written axisCmd (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine ⟨Y,J,q,run,bill,rows20,all21,mem,?_,hold,st',bf⟩
  intro i a b
  apply same
  intro v h
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact a
  exact b

#print axioms ordinary
end WordRAM.FieldCPU.Restart.Count
