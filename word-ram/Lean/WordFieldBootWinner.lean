import WordFieldBootNative
import WordLowSeedEntry
/-! No physical alignment premise relating the boot control state and
the symbolic preamble.  Equality of the complete padded table follows
from Fill; equality of the two chosen pivot pairs from strict score
separation.  The native file does not depend on the ghost prices. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

open PortController (grand)
open ParityPriceDigits (count)
open PortPivot (trail lead)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {prog : PortChart.Cmd}
open Native.Pane (Directory address)
open PortPivot (phase2)
open StencilRelink (Buffer)

variable {front back : List Code}

open WordRelative.Source (boot seed Good atEnd stopAt)
open Native.Low32.Seed (writtenStart)
open PortChart (fromResume fullStart)
open WordBootAuxCPU (atPC)

theorem original (big : 4≤u.m) (data : PortController.Fill u z.field u.m 0)
    (D : Job F P) (eq : D.u=u) : z.field=D.x.field := by
  subst u
  have pos : 0<PortController.span D.u := by unfold PortController.span;omega
  funext i
  have e : PortController.loc D.u (i/PortController.span D.u) (i%PortController.span D.u) = i := by
    rw [PortController.loc,Nat.mul_comm,Nat.div_add_mod]
  exact ((congrArg z.field e.symm).trans
    (data _ _ (Nat.mod_lt i pos))).trans
    (((congrArg D.x.field e.symm).trans (D.raw _ _ (Nat.mod_lt i pos))).symm)

def RoomFor (T : TensorBlocks.Table) (front back : List Code) (ret : Nat)
    (u : Input F P) (z : Ctrl F P) (n : Nat) : Prop :=
  Bounded z n ∧ static (erase (program T front ret back))≤n ∧ bridge T front.length≤n ∧
    ret≤n ∧ u.n≤n

abbrev Base (u : Input F P) (z : Ctrl F P) :=
  FiveStore.initial (phase2 u (PortPivot.record z)).M

def Result (T : TensorBlocks.Table) (u : Input F P) (z : Ctrl F P)
    (b n : Nat) (line : ForestLine.Executable.Frontline F P) (Y : Tape F) : Prop :=
  let dst:=directory T u.n
  let N:=PortBill.physical u.n
  Native.Pane.Directory b n dst N Y line id ∧
    Buffer T (Base u z) N (FiveBound.width u.n) dst Y ∧
    dst+64*N≤Y.ix (header T+1) ∧
    WordField.Model line id (PortController.span u) (Base u z)

theorem winner (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (height : z.index 0=u.m) (pairs : z.index 1=u.g)
    (zero : z.index 2=0) (cnt : z.index 4=count u)
    (endAt : z.index 6=u.m*PortController.span u)
    (data : PortController.Fill u z.field u.m 0) (empty : z.result=[])
    (a : PortController.Written sc u z (grand u))
    (win : PortPivot.Winner u z (PortPivot.record z))
    (room : RoomFor T front back ret u z n)
    (cap : Small b (n+charge u)) :
    ∃ Y j, Native.Run C (env C u weights) (program T front ret back)
        (atPC (lower b C z) H front.length)
        (.step (state C H (pack z Y ret))) j ∧
      j≤charge u ∧ Result T u z b (n+charge u) (seed ok).x.line Y ∧
      Start (program T front ret back) u (pack z Y ret) (n+charge u) := by
  obtain ⟨pre,h,y,j,tr,rem,pc,fresh⟩ :=
    fullStart T PortChart.PriceBank.program 4 [] sc legal even big PortChart.PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) rem
  let J:=fromResume T h legal even
  have start : PortWeighted.Started T PortChart.PriceBank.program J y :=
    PortWeighted.started pc fresh
  have eq : (seed ok).x=initial T J y := by
    change WordRelative.Source.initialSheet T sc u (WordRelative.Source.clean u (boot T sc u))=_
    rw [e];rfl
  have dd : PortPivot.record z=J.d :=
    Native.Low32.Seed.Gate.Serial.unique a (writtenStart J) win J.start.first.optimal
  let X : Tape F:=⟨z.index,z.field⟩
  have input : InputAt J X:=⟨height,pairs,zero,cnt,endAt,congrArg PortPivot.Bid.line dd,
    congrArg PortPivot.Bid.top dd,congrArg PortPivot.Bid.mate dd,original big data J rfl⟩
  obtain ⟨bound,stat,mid,low,size⟩:=room
  have pre₀ : Start (program T front ret back) J.u (pack J.x X front.length) n :=
    ⟨⟨Nat.le_trans (show front.length≤bridge T front.length from by unfold bridge;omega) mid,
      bound.2⟩,stat,Nat.le_trans legal.2.1 size,
      by change u.g≤n;unfold Input.n at size;omega,size⟩
  obtain ⟨Y,k,c,v,d,t,g,p,r⟩:=execute C H weights input rfl rfl start pre₀ mid low cap
  have result : J.x.result=z.result:=J.start.start.mem.frame.empty.trans empty.symm
  have before : state C H (pack J.x X front.length) = atPC (lower b C z) H front.length := by
    simp only [state,atPC,lower,pack,result,go,X]
  have done : state C H (pack J.x Y ret)=state C H (pack z Y ret) := by
    simp only [state,lower,pack,result]
  rw [before,done] at r
  refine ⟨Y,k,r,c,?_,⟨p.moves,p.prog,p.rows,p.pairs,p.columns⟩⟩
  rw [eq]
  unfold Result Base
  rw [dd]
  exact ⟨v,d,by rw [t];exact g,model start⟩

#print axioms winner
end Gauss
end WordRAM.FieldCPU
