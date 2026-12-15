import WordFieldReturnArmed
import WordFieldRosterSignal
import WordFieldReturnWing
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}

def confirm (rel:Bool):List Code:=[.capture .terms (.reg 19),lossWord rel,.lit .blk 1]

theorem confirmed (front tail:List Code) (room:Small b (front.length+2))
    (key:Keyed σ N loss rel) (a:Armed H.env g i j R L)
    (valid:Double.Valid N g U) (tree:Fork U i j g.fork) :
    ∃A cost,Run codec I (front++confirm rel++tail) (atPC σ H front.length)
      (.step (atPC σ A (front.length+3))) cost ∧ cost≤7 ∧
      A.main=H.main ∧ A.aux=H.aux ∧ Settings A.env N loss (some g) ∧ Fired A.env N g ∧
      Stored A.env R L:=by
  have entry (k:Nat) (m:k<3):=WordBootCell.embedded front (confirm rel) tail k m
  let B:=save H .terms N
  let D:=save B .old (except loss)
  let Y:=save D .blk 1
  have t:=WordBootGate.captureAt (H:=H) (C:=codec) (I:=I) (σ:=σ) (dst:=.terms) (a:=.reg 19)
    (room.down (show front.length+0≤front.length+2 by omega)) (entry 0 (by decide))
  have ek:labelAt σ (.reg 19)=N:=key.size
  have fs:=WordBootGate.captured σ (.reg 19)
  rw [ek] at t fs
  have c:Const B.env:=⟨a.cn.one,a.cn.neg,a.cn.space⟩
  obtain ⟨q,f,le,old⟩:=keyAt (C:=codec) (I:=I) (file:=B) key (entry 1 (by decide))
    (room.down (by omega)) c
  have e:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (dst:=.blk)
    room (entry 2 (by decide)) a.cn.one.fit
  have cn:Const Y.env:=⟨a.cn.one,a.cn.neg,a.cn.space⟩
  exact ⟨Y,_,.more t (.more f (.one e)),by omega,rfl,rfl,
    ⟨cn,ownEnv H .terms fs,old,ownEnv D .blk a.cn.one.fit⟩,
    ⟨a.first,a.last,a.tip,U,i,j,valid,tree,a.blocks,a.width⟩,a.stored.blocks,a.stored.width⟩

def arm (rel:Bool) := wing++confirm rel++litPlan++reset

theorem loaded (front tail:List Code) (room:Small b (front.length+17))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (sn:Small b (physical u.n+1))
    (key:Keyed σ (physical u.n) loss rel)
    (src:Source file g i j R L)
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U i j g.fork)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++arm rel++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+18))) fee ∧ fee≤774*physical u.n+379 ∧
      Placed Y.main y ∧ Index Y.main (physical u.n) y.book ∧
      Present Y.main (physical u.n) (axes y) ∧ Live Y.main (physical u.n) g.desk.s ∧
      History Y.main y.book (physical u.n) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ atReg Y.env .blocks R ∧ atReg Y.env .width L ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  let f:=front++wing
  let f₂:=f++confirm rel
  let f₃:=f₂++litPlan
  have l:f.length=front.length+8:=by rw [show f=front++wing by rfl,List.length_append];rfl
  have l₂:f₂.length=front.length+11:=by unfold f₂;rw [List.length_append,l];rfl
  have l₃:f₃.length=front.length+16:=by unfold f₃;rw [List.length_append,l₂];rfl
  obtain ⟨B,r₁,a,m₁,u₁,_⟩:=orient (codec:=codec) (I:=I) (σ:=σ) front
    (confirm rel++litPlan++reset++tail) (room.down (by omega)) src
  obtain ⟨J,j₀,r₂,c₂,m₂,u₂,set,fire,park⟩:=confirmed (codec:=codec) (I:=I)
    f (litPlan++reset++tail) (room.down (by omega)) key a valid tree
  rw [m₁] at m₂
  obtain ⟨Z,n₀,r₃,c₃,pl,ix,pr,live,hist,u₃,st,reg,ot,fr⟩:=activated
    (codec:=codec) (I:=I) (σ:=σ) f₂ (reset++tail) (room.down (by omega)) step tr legal reach reach'
      (show Placed J.main x by rw [m₂];exact s) p set sn fire (by rw [m₂];exact base)
  have recover:Stored Z.env R L:=by
    constructor <;> unfold atReg <;> rw [reg _ (by decide) (by decide)]
    · exact park.blocks
    exact park.width
  obtain ⟨Y,r₄,bl,wi,m₄,u₄,regs⟩:=restore (codec:=codec) (I:=I) (σ:=σ)
    f₃ tail (room.down (by omega)) recover
  rw [l] at r₂
  rw [l₂] at r₃
  rw [l₃] at r₄
  simp only [arm,f₃,f₂,f,List.append_assoc] at r₁ r₂ r₃ r₄ ⊢
  refine ⟨Y,_,r₁.append (r₂.append (r₃.append r₄)),by omega,?_,?_,?_,?_,?_,
    u₄.trans (u₃.trans (u₂.trans u₁)),?_,bl,wi,?_,?_⟩
  · rw [m₄];exact pl
  · rw [m₄];exact ix
  · rw [m₄];exact pr
  · rw [m₄];exact live
  · rw [m₄];exact hist
  · unfold atReg;rw [regs _ (by decide) (by decide)];exact st
  · rw [m₄,←m₂];exact ot
  rw [m₄,←m₂];exact fr
#print axioms confirmed
#print axioms loaded
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
