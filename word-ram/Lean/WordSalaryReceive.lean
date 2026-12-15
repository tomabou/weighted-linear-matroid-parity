import WordBootWeightAbs
import WordSalaryPulse
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

def receive (pc : Nat) : List Code:=[.compute false .ti (.reg .terms)] ++
  Gather.code (pc+1) ++ [.execute false flags]
theorem spanAt (p : Nat) : (receive p).length=12:=rfl

theorem dispatch (front tail : List Code) (room : Small b (front.length+11))
    (size : Small b (2*grand u+1)) (width : 0<w) (cap : grand u≤R*w)
    (s : Setup file.env Q.origin d R w) (count : atReg file.env .terms (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (tab : TripleTable file V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner) :
    ∃out q,Run C I (front++receive front.length++tail)
      (atPC σ file front.length) (.step (atPC σ out (front.length+12))) q ∧
      q≤22+905*grand u ∧ out.aux=file.aux ∧
      Setup out.env Q.origin d R w ∧ atReg out.env .ti (grand u) ∧
      TripleTable out V M m R w K ∧
      flipAt out.main x (span u) ∧
      (∀j<grand u,get out.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j) ∧
      ∃g,Frame file.main g (grand u) d ∧ Write.Stable file.main g ∧ Same g out.main 11 0 1 := by
  let n:=grand u
  let A:=save file .ti n
  let head:=front++[Code.compute false .ti (.reg .terms)]
  let rest:=[Code.execute false flags]++tail
  let pr:=front++receive front.length++tail
  have ent (k : Nat) (l : k<12):=WordBootCell.embedded front (receive front.length) tail k l
  have key:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.ti) (pr:=pr)
    (room.down (show front.length+0≤front.length+11 by omega)) (ent 0 (by decide)) (var_read count) count.fit
  have pos : Setup A.env Q.origin d R w:=⟨⟨s.one,s.neg,s.space⟩,s.source,s.target,s.br,s.bw⟩
  have layout : Gather.Placed pr (front.length+1):=by
    have t:=Gather.placed head rest
    have len : head.length=front.length+1:=by simp [head]
    rw [len] at t
    simp only [pr,receive,head,rest,List.append_assoc] at t ⊢
    exact t
  have src : Gather.Row A.aux Q.origin R w n (WordRAM.FieldCPU.Pulse.delta sc u x):=
    WordRAM.FieldCPU.Pulse.row (file:=file) ready c tab common cap
  obtain ⟨B,r,done,aux,pin,post⟩:=Gather.exactLoad (C:=C) (I:=I) (σ:=σ) (file:=A)
    layout (room.down (by omega)) (size.down (show n+1≤2*grand u+1 by unfold n;omega)) width
    pos count src
  have ti : atReg B.env .ti n:=by
    unfold atReg;rw [pin];exact ownEnv file .ti count.fit
  have digits : ∀j<grand u,get B.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j:=by
    intro j mj
    rw [done.digits j (by omega) (by unfold n;omega),Word.pad,ite_eq_left mj]
  obtain ⟨g,t,p,same,turn,le⟩:=produce post.toConst (size.down (by omega)) post.target ti ready c digits n (Nat.le_refl _)
  rw [show 2*n=span u from totalColumns u ready.state.even] at turn
  have endOp:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B) (prog:=pr) (cmd:=flags)
    room (ent 11 (by decide)) (Exec.loop (var_read ti) p)
  have rd : g .digit=file.main .digit:=(same.other .digit (by decide)).trans done.main
  refine ⟨_,_,Run.more key (r.append (.one endOp)),?_,aux,post,ti,
    ⟨post.br,post.bw,by change WordRAM.Table B.aux _ _ _ _;rw [aux];exact tab.aux,
      ?_,tab.norm,tab.size⟩,turn,?_,B.main,done.toFrame,done.toStable,same⟩
  · unfold n at *;omega
  · intro i mi
    change get g .digit _ _ _=_
    unfold get;rw [rd];exact tab.main _ mi
  intro j mj
  change get g .gram _ _ _=_
  rw [same.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
  exact digits _ mj

#print axioms dispatch

end Carry.Switch
end Salary
end WordRAM.Native.Low32

