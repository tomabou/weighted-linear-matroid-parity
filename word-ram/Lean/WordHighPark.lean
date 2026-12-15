import WordGaugeScalarGift
import WordRepackReset
namespace WordRAM.Native.Reentry
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A H B G : File b} {L : Nat→Nat→Int}


def park : Cmd :=
  .both (.store .label (lit 26) .zero .zero (.reg .blocks))
  (.both (.store .label (lit 26) .zero (.reg .labels) (.reg .width))
    (.store .label (lit 26) .zero (lit 2) (.reg .hit)))

def parked (h : Mem b) (r w m : Nat) :=
  put (put (put h .label 26 0 0 r) .label 26 0 1 w) .label 26 0 2 m

structure Saved (h : Mem b) (r w m : Nat) : Prop where
  rows : get h .label 26 0 0=r
  width : get h .label 26 0 1=w
  hit : get h .label 26 0 2=m

theorem parkOK (cn : Const H.env) (tab : TripleTable H V M m r w K) (hit : atReg H.env .hit m) :
    Exec H.aux H.env park (parked H.aux r w m) 175 ∧ Saved (parked H.aux r w m) r w m := by
  have sr:=nat_fits tab.br.small
  have sw:=nat_fits tab.bw.small
  have sm:=nat_fits hit.small
  have s26:=cn.space.down (show 26≤66 by decide)
  have s1:=cn.space.down (show 1≤66 by decide)
  have s2:=cn.space.down (show 2≤66 by decide)
  have s0:=cn.space.down (show 0≤66 by decide)
  refine ⟨.both (.store (cn.literal 26 (by decide)) zero_read zero_read (var_read tab.br))
    (.both (.store (cn.literal 26 (by decide)) zero_read (var_read cn.one) (var_read tab.bw))
      (.store (cn.literal 26 (by decide)) zero_read (cn.literal 2 (by decide)) (var_read hit))),?_⟩
  constructor <;> simp [parked,get,put,idx_eq s26,idx_eq s1,idx_eq s2,idx_eq s0,decode sr,decode sw,decode sm]

theorem parkSlot {pc : Nat} (s : Charged c A H L r w K) (fit : Small b pc)
    (entry : prog.getD pc (.ordinary .abort)=.execute true park) :
    ∃B, Run C I prog (atPC σ H pc) (.step (atPC σ B (pc+1))) 176 ∧
      Charged c A B L r w K ∧ Saved B.aux r w (shiftEnd (contactAt c).x.harvest u) ∧
      B.main=H.main ∧ B.env=H.env := by
  obtain ⟨V,M,tab,h⟩:=s.slots
  obtain ⟨ex,kept⟩:=parkOK s.reg.fixed tab s.reg.dst
  have t:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=H) (l:=true) (c:=park) fit entry ex
  refine ⟨_,.one t,⟨s.prices,s.index,s.prev,s.labels,s.turns,s.roster,s.history,
    ⟨⟨s.reg.src,s.reg.dst,s.reg.blk,s.reg.dig⟩,s.reg.fixed⟩,
    s.dir,s.raw,s.address,s.source,s.align,V,M,⟨tab.br,tab.bw,⟨?_,?_⟩,tab.main,tab.norm,tab.size⟩,h⟩,kept,rfl,rfl⟩
  · intro i hi j hj k hk
    simpa [File.save,parked,get,put] using tab.aux.digits i hi j hj k hk
  intro i hi j hj k hk
  simpa [File.save,parked,get,put] using tab.aux.matrix i hi j hj k hk

#print axioms parkSlot
end WordRAM.Native.Reentry
