import PortOwnerAwake
import PortArmDraw

/-! The same raw stack walk handles an ordinary contact and a forced
recut. In the latter case the zero-price panel need not be a LiveState:
only sender-chain data and the exact two residual arms are used. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}


structure Bundle (a d:Desk F P) (ms ds:Nat→Option Nat) (b:Units a.s.g Nat)
    (i j:Nat) (c:Cutout) : Prop where
  view : AwakeView a d ms ds
  tree : Fork b i j c
  prev : b.prev=a.s.prev
  live : ∀{v},a.s.g.role v=.plus→v∈a.shelf.axes

theorem joinWay (one:Way b i xs p) (two:Way b p ys j) : Way b i (xs++ys) j := by
  induction one with
  | last => exact two
  | next on l _ ih => exact .next on l (ih two)

theorem prefixTrim (f:Nat→Nat) (same:f i=f j) (zs xs ys:List Nat) (r:Nat) :
    trim f r r (zs++i::xs) (zs++j::ys)=trim f i j xs ys := by
  induction zs generalizing r with
  | nil => simp only [List.nil_append,trim,ite_eq_left same]
  | cons x xs ih => rw [List.cons_append,List.cons_append,trim,ite_eq_left rfl,ih]

variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.before : d.s.before c=a.s.before c := by
  simp only [Book.before,Cutout.parent,o.view.prev _ (o.live (start o.tree.left)) (start o.tree.left)]

theorem Bundle.mouth : d.s.mouth c=a.s.mouth c :=
  o.view.gate _ (o.live o.tree.root.1) o.tree.root.1

theorem Bundle.trimmed : trim d.s.g.block c.i c.j c.xs c.ys=c := by
  have apart:=o.tree.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at apart
  cases l:c.xs with
  | nil => rw [trim,←l] <;> simp
  | cons u us =>
    cases r:c.ys with
    | nil => rw [trim,←l,←r] <;> simp
    | cons v vs =>
      have m:u∈c.xs:=by rw [l];exact List.mem_cons_self
      have n:v∈c.ys:=by rw [r];exact List.mem_cons_self
      have ne:d.s.g.block u≠d.s.g.block v:=fun eq=>apart.2.2 _
        (List.mem_map_of_mem m) _ (List.mem_reverse.mpr (List.mem_map_of_mem n))
        ((o.view.same (o.live (ForestLine.Executable.pointOn o.tree.left m))
         (o.live (ForestLine.Executable.pointOn o.tree.right n))).mp eq)
      rw [trim,ite_eq_right ne,←l,←r]

theorem Bundle.sound (bd:∀i∈a.shelf.axes,i<N) : Sound N d.s c := by
  have l:=o.tree.root.1
  have prev : d.s.prev (d.s.g.block c.neck)=d.s.before c := by
    rw [o.view.prev _ (o.live l) l,o.before,Book.before,←o.prev]
    exact o.tree.root.2.2
  refine ⟨o.tree.nonempty,prev,?_⟩
  intro v h
  have p:b.prev (a.s.g.block c.neck)=some v:=by
    rw [o.prev,←o.view.prev _ (o.live l) l,prev,h]
  exact bd _ (o.live (b.parent _ _ l p).1)

theorem Bundle.rise (bd:∀i∈a.shelf.axes,i<N)
    (path:Way b p xs q) (first:b.prev (a.s.g.block p)=none) : Journey d.s N q (p::xs) := by
  have step (w) (m:a.s.g.role w=.plus) : d.s.prev (d.s.g.block w)=b.prev (a.s.g.block w) := by
    rw [o.view.prev _ (o.live m) m,o.prev]
  have extend {v z:Nat} {as₀:List Nat} (h:Way b v as₀ z) (ys:List Nat)
      (init:Rise d.s N v ys) : Rise d.s N z (ys++as₀) := by
    induction h generalizing ys with
    | last => simpa using init
    | @next v w ws x sw link _ ih =>
      have a : Rise d.s N w (ys++[w]) := .next (bd _ (o.live sw))
        ((step w sw).trans link) init
      simpa using ih _ a
  have z:Rise d.s N q (p::xs):=extend path [p]
    (.root (bd _ (o.live (start path))) ((step _ (start path)).trans first))
  have sub : p::xs ⊆ List.range N:=fun {_} m=>List.mem_range.mpr (z.bounded _ m)
  exact ⟨z,by simpa using ParityDefect.subset_bound (ForestLine.Executable.steps path) sub⟩

theorem Bundle.pair (bd:∀i∈a.shelf.axes,i<N) :
    ∃m n left right, Journey d.s N i (m::left) ∧ Journey d.s N j (n::right) ∧
      trim d.s.g.block m n left right=c := by
  have share : d.s.g.block c.i=d.s.g.block c.j :=
    o.view.together _ (o.live (start o.tree.left)) _ (o.live (start o.tree.right)) o.tree.share
  cases root:b.prev (a.s.g.block c.i) with
  | none =>
    exact ⟨_,_,_,_,o.rise bd o.tree.left root,o.rise bd o.tree.right
      (by rw [←o.tree.share,root]),o.trimmed⟩
  | some r =>
    have live:=(b.parent _ _ (start o.tree.left) root).1
    obtain ⟨first,path⟩:=ParitySenderTrack.generated b live
    have one:=joinWay path (.next (start o.tree.left) root o.tree.left)
    have two:=joinWay path (.next (start o.tree.right) (by rw [←o.tree.share,root]) o.tree.right)
    exact ⟨_,_,_,_,o.rise bd one first,o.rise bd two first,
      (prefixTrim _ share _ _ _ _).trans o.trimmed⟩

theorem Bundle.draw (sc:Scalars P) (u:Input F P)
    (bd:∀i∈a.shelf.axes,i<N) (low:36<T) (loc:x.index 12=T) (dim:x.index 1=N)
    (dir:Directory T N x d.s) (one:x.index 30=i) (two:x.index 31=j) :
    ∃y,Runs sc u PortArm.Stack.draw x y (173*N+69) ∧ PortArm.Stack.Keep x y 10 36 T (T+8*N) ∧
      Result T N y d.s c := by
  obtain ⟨_,_,_,_,l,r,e⟩:=o.pair bd
  obtain ⟨y,run,h,res⟩:=PortArm.Stack.drawRaw sc u low loc dim dir one two
    (bd _ (o.live (finish o.tree.left))) (bd _ (o.live (finish o.tree.right)))
    l r (by rw [e];exact o.sound bd)
  exact ⟨y,run,h,e ▸ res⟩

#print axioms joinWay
#print axioms prefixTrim
#print axioms Bundle.before
#print axioms Bundle.mouth
#print axioms Bundle.trimmed
#print axioms Bundle.sound
#print axioms Bundle.rise
#print axioms Bundle.pair
#print axioms Bundle.draw
end PortEpoch.Physical.Recut
