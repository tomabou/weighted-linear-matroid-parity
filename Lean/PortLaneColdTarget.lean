import PortLaneColdPC
import PortNativeHost
import PortNativePC
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Reduction after startup and the concrete typed cold lane launch. The continuation starts on the actual program
counter, with no task or oracle supplied at runtime. -/
namespace PortLaneColdTarget
open Lean.Grind ParityCode ParityRectRun
open PortChart hiding physical
open PortTracked hiding Interior
open PortNative (Interior)
open PortLaneColdLaunch (middle cursor enter Init)
open PortSeedStage (threshold)
open PortController (step join)
open PortPivot (phase2)
open TensorBlocks (Table)
open RollKernel (Recipe)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortResidual (period)
open FiveBound (width)
open StencilRelink (Buffer)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y z : Ctrl F P} {t : Table} {u : Input F P}

open PortPrefix (Certified)
open PortResidual (monotone tariff)
open PortLaunch (initialLog)
open PortChart.PriceBank (program)
variable {sc : Scalars P} {C : Nat}


def Post (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (rest gap tail : Program) (c deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D x)
    (trees : PortRecordBank.Trees), D.reserve=RollRoute.reserve a.tab →
      D.header=header a.tab → Init (2*D.N) prior y trees →
      ∃ h : Interior a price reject ret (middle a price rest) gap tail D.sc D.u c deg,
        h.inside (D.u.m-4) (initialLog D) (jump y (cursor a price))

theorem solve (pass : UniformPrice price C) (wide : 128≤header a.tab) (hc : threshold a.tab≤c)
    (next : Post a price reject ret rest gap tail c deg)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (step (body a price reject ret (middle a price rest) gap tail)
      sc u) u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a c deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := first a price reject ret (middle a price rest) gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : Start a.tab price D y := start rfl pc b
  obtain ⟨w,z,prior,trees,j,r,time,ready⟩ := enter a reject ret rest gap tail rfl wide hc deg st
  obtain ⟨inside,g⟩ := next F P D w z prior trees rfl rfl ready
  obtain ⟨k,o,q,ok,m⟩ := PortNative.finish legal even big inside st.state.saved r time g
  exact ⟨i,k,o,chain p q,ok,lim,m⟩

theorem precision (hk : 0<k) (pass : UniformPrice price C) (wide : 128≤header a.tab) (hc : threshold a.tab≤c)
    (next : Post a price reject ret rest gap tail c deg) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program
          (body a price reject ret (middle a price rest) gap tail)) k A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C c deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := first a price reject ret (middle a price rest) gap tail
    rw [eq]
    exact startSmall a.tab (debit a.tab price) suffix sc k A legal easy
  obtain ⟨i,j,o,w,right,lead,last⟩ :=
    solve pass wide hc next sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead last
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (c deg : Nat), 128≤header a.tab ∧ threshold a.tab≤c ∧ Post a program reject ret rest gap tail c deg) :
    FiveMachine.Goal := by
  intro k hk
  obtain ⟨a,r,t,b,g,l,c,d,wide,cap,p⟩ := impl k hk
  obtain ⟨A,pos,solved⟩ := precision hk PriceBank.uniform wide cap p
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms solve
#print axioms target
end PortLaneColdTarget
