import WordFieldArrange
/-! The direct writer and row-major copy precede the physical index
constructor. The entire five-lane header region survives startup. -/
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

def loaded (T : TensorBlocks.Table) := bind T ;;ₜ moveChart ;;ₜ StencilStartup.cmd T
def fee (n : Nat) :=
  180*(64*n)+137 + (5+((64*n)*(64*n)*5+1)+StencilStartup.fee n)

theorem startup (a : Mapped D X) (r : D.reserve=RollRoute.reserve T)
    (l : D.header=header T) (source : PortWeighted.Started T prog D y)
    (hi : arena T D+16*D.N≤n) (cap : Small b n) :
    ∃ Y, Runs (loaded T) X Y (fee D.u.n) ∧ View b n T D y Y ∧
      Buffer T (panel D) D.N (FiveBound.width D.u.n) (arena T D) Y ∧
      Y.ix (header T+1)=high D ∧ arena T D+64*D.N≤high D := by
  obtain ⟨U,p,u,v⟩:=arrange a l source hi cap
  obtain ⟨V,g,w⟩:=copy u
  obtain ⟨Y,h,t,d⟩:=StencilBufferIO.start (chart u r l w)
  have lo : 64≤arena T D+11*D.N := (gap D l).1
  have endAt : arena T D+64*D.N≤high D := (gap D l).2
  refine ⟨Y,p.seq (g.seq h),preserve v source ?_,t,d.base,endAt⟩
  intro i first last
  rw [d.free _ (show arena T D+D.N*9≤i by omega) (by omega),w.fixed _ (by omega)]

theorem fee_bound (n : Nat) (hn : 0<n) : fee n≤523*(64*n)*(64*n) := by
  have area : 64*(64*n)≤(64*n)*(64*n):=Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc,fee,StencilStartup.fee,Nat.pow_two]
  omega

#print axioms startup
#print axioms fee_bound
end Gauss
end WordRAM.FieldCPU
