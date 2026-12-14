import PortStripsItem

/-! One forward scan over an ordered strip. Only its observed survivors
are emitted, in the given order, including duplicate equal heights. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}


structure Ready (t : Table) (u : Input F P) (R : Nat) (ρ : Nat → Role)
    (φ : Role) (xs : List Nat) (x : Ctrl F P) : Prop where
  low : 100≤x.index 63
  hi : x.index 64≤x.index 73
  finish : x.index 64=x.index 63+3*xs.length
  live : Block x.index (x.index 63) (stream t u R xs)
  role : x.index 67=code φ
  upper : x.index 73+xs.length≤bank u.n R
  words : ∀ i∈xs,100≤bank u.n R+i ∧ x.index (bank u.n R+i)=code (ρ i)

def read := loop (.le 64 63) item

theorem Ready.scan (sc : Scalars P) (h : Ready t u R ρ φ xs x) :
    ∃ y,Runs sc u read x y (13*xs.length+1) ∧
      Emit x y (selected ρ φ (queueBase t u) xs) := by
  induction xs generalizing x with
  | nil =>
    have bound : x.index 64=x.index 63 := h.finish
    have lo := h.low
    have hi := h.hi
    exact ⟨x,Runs.stop _ _ (show test x (.le 64 63) by rw [test,bound];exact Nat.le_refl _) item,
      Emit.id (by omega)⟩
  | cons i xs ih =>
    have lo := h.low
    have hi := h.hi
    have last := h.finish
    rw [List.length_cons] at last
    have here : Block x.index (x.index 63) (three t u R i++stream t u R xs) := h.live
    obtain ⟨⟨_,p,q,_⟩,tail⟩ := here.split
    obtain ⟨up,w⟩ := h.words i List.mem_cons_self
    obtain ⟨b,r,v,c,d,e⟩ := inspect sc u lo (by omega) h.role p up w q
    have dest := v.stop
    have next : Ready t u R ρ φ xs b := by
      have bound := h.upper
      rw [List.length_cons] at bound
      have advance : b.index 73≤x.index 73+1 := by
        unfold one at dest
        split at dest <;> simp only [List.length_cons,List.length_nil] at dest <;> omega
      refine ⟨by omega,by omega,by omega,?_,e.trans h.role,by omega,?_⟩
      · rw [c]
        change Block x.index (x.index 63+3) (stream t u R xs) at tail
        apply tail.copy
        rw [len]
        intro j l m
        exact v.same _ (by unfold spare;omega) (by omega)
      intro j m
      obtain ⟨b₀,b₁⟩ := h.words j (List.mem_cons_of_mem _ m)
      exact ⟨b₀,(v.same _ (by unfold spare;omega) (by omega)).trans b₁⟩
    obtain ⟨y,m,g⟩ := ih next
    have keep := Runs.again (show ¬test x (.le 64 63) by rw [test];omega) r m
    rw [selected_cons]
    exact ⟨y,keep.mono (by rw [List.length_cons];omega),v.join g⟩

#print axioms Ready.scan
end PortStrips
