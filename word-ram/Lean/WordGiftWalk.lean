import WordGiftPortal
import WordGaugeLaunch

namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

def up (A₀ : Desk F P) (x : Nat) :=
  (A₀.s.prev (A₀.s.g.block x)).getD x

def climb (A₀ : Desk F P) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => up A₀ (climb A₀ x t)

theorem rotate (A₀ : Desk F P) (x n : Nat) :
    climb A₀ x (n+1)=climb A₀ (up A₀ x) n :=by
  induction n with
  | zero => rfl
  | succ n ih=>rw [climb,ih];rfl

theorem detail (A₀ : Desk F P) (x : Nat) (l : List Nat) (n : Nat) :
    (climbArray A₀.s.g.block A₀.s.prev n x l).1=climb A₀ x n:=by
  induction n generalizing x l with
  | zero => rfl
  | succ n ih=>
    rw [climbArray,rotate,up]
    cases e : A₀.s.prev (A₀.s.g.block x) with
    | none=>
      change x=climb A₀ x n
      clear ih
      induction n with
      | zero=>rfl
      | succ t h=>simp [climb,up,e,←h]
    | some y=>exact ih y (x::l)

theorem enough (v : A₀.LiveState sc) (hp : A₀.s.g.role i=.plus)
    (inside : ∀j∈A₀.shelf.axes,j<N) :
    A₀.s.g.block (climb A₀ i N)=A₀.ancestorAt i :=by
  rw [←detail _ _ [],Desk.ancestorAt,v.trackRead hp]
  obtain ⟨root,route⟩ := generated v.family hp
  generalize e : track v.family i = z at root route ⊢
  obtain ⟨x,l⟩ := z
  change Way v.family x l i at route
  change v.family.prev (A₀.s.g.block x) = none at root
  have sub : (x::l) ⊆ List.range N := by
    intro j h
    have on : A₀.s.g.role j = .plus := by
      rcases List.mem_cons.mp h with rfl|u
      · exact ParitySenderTrack.start route
      exact pointOn route u
    exact List.mem_range.mpr (inside _ (v.live on))
  have lim := ParityDefect.subset_bound (steps route) sub
  rw [List.length_cons,List.length_range] at lim
  change A₀.s.g.block (climbArray A₀.s.g.block v.family.prev N i []).1 = _
  rw [climbed route _ (by omega),show N-l.length = (N-l.length-1)+1 by omega,
      climbArray,root]

theorem progress (v : A₀.LiveState sc) (hp : A₀.s.g.role i=.plus) (t : Nat) :
    A₀.s.g.role (climb A₀ i t)=.plus:=by
  induction t with
  | zero=>exact hp
  | succ t ih=>
    rw [climb,up]
    cases l : A₀.s.prev (A₀.s.g.block (climb A₀ i t)) with
    | none=>exact ih
    | some y=>exact (v.family.parent _ _ ih l).1

#print axioms enough
end WordRAM.Native.Consult.Cross
