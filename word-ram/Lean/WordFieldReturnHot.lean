import WordFieldReturnGate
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

def hot : List Code:=wing++[.lit .blk 1]++litPlan++reset

theorem loadedHot (front tail:List Code) (room:Small b (front.length+15))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (sn:Small b (physical u.n+1))
    (size:atReg file.env .terms (physical u.n)) (lost:atReg file.env .old (except loss))
    (src:Source file g i j R L)
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U i j g.fork)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++hot++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+16))) fee ∧ fee≤774*physical u.n+373 ∧
      Placed Y.main y ∧ Index Y.main (physical u.n) y.book ∧
      Present Y.main (physical u.n) (axes y) ∧ Live Y.main (physical u.n) g.desk.s ∧
      History Y.main y.book (physical u.n) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ atReg Y.env .blocks R ∧ atReg Y.env .width L ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  let f:=front++wing
  let f₂:=f++[Code.lit .blk 1]
  let f₃:=f₂++litPlan
  have l:f.length=front.length+8:=by rw [show f=front++wing by rfl,List.length_append];rfl
  have l₂:f₂.length=front.length+9:=by unfold f₂;rw [List.length_append,l];rfl
  have l₃:f₃.length=front.length+14:=by unfold f₃;rw [List.length_append,l₂];rfl
  obtain ⟨B,r₁,a,m₁,u₁,w₁,_,w₂⟩:=orient (codec:=codec) (I:=I) (σ:=σ) front
    ([.lit .blk 1]++litPlan++reset++tail) (room.down (by omega)) src
  let J:=save B .blk 1
  have r₂:Run codec I (f++[.lit .blk 1]++(litPlan++reset++tail)) (atPC σ B f.length)
      (.step (atPC σ J (f.length+1))) 1:=.one (WordBootWeightInit.litAt
       (room.down (by omega)) (WordBootCell.embedded f [Code.lit .blk 1] (litPlan++reset++tail) 0
       (by decide)) a.cn.one.fit)
  have m₂:J.main=file.main:=m₁
  have u₂:J.aux=B.aux:=rfl
  have cn:Const J.env:=⟨a.cn.one,a.cn.neg,a.cn.space⟩
  have set:Settings J.env (physical u.n) loss (some g):=
    ⟨cn,show atReg B.env .terms (physical u.n) by unfold atReg;rw [w₁];exact size,
      show atReg B.env .old (except loss) by unfold atReg;rw [w₂];exact lost,
      ownEnv B .blk a.cn.one.fit⟩
  have fire:Fired J.env (physical u.n) g:=⟨a.first,a.last,a.tip,U,i,j,valid,tree,a.blocks,a.width⟩
  have park:Stored J.env R L:=⟨a.stored.blocks,a.stored.width⟩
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
  simp only [hot,f₃,f₂,f,List.append_assoc] at r₁ r₂ r₃ r₄ ⊢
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
#print axioms loadedHot
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
