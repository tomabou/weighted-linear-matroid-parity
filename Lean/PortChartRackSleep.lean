import PortChartRackBare

/-! Any dictionary of valid dormant normal ports gives a genuine initial sleeping state and literal exterior shield. No future growth, progression or safety property is passed as an input. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

variable {routes : Nat→List Nat} {origin : Lex P}
variable (v : Vault sc u g w) (even : u.m%2=0)
include v

open ForestLine (mate)
variable (reg : Dormant sc u g w routes)
include reg

theorem siteNamed (top : Top w k) (site : (roster w routes k).site i) :
    i∈g.axes ∧ headKey w i = some k := by
  rcases site with rfl|mi
  · exact ⟨budAxis v top.1,topBud v top⟩
  have on := reg.inner k top i mi
  exact ⟨v.scope _ top.1 _ on, (headKey_iff v).mpr ⟨top,cabin_iff.mpr (.inl on)⟩⟩

theorem resting (top : Top w k) :
    (desk u g w origin routes).Resting sc (roster w routes k) (grand u+k) := by
  refine ⟨?_,reg.occupied _ top,?_,reg.localPrice _ top⟩
  · intro m
    exact Bool.false_ne_true ((exclusive v top.1).1.symm.trans (reg.inner k top _ m))
  intro i m
  obtain ⟨axis,key⟩ := siteNamed v reg top m
  exact ⟨axis,show block u w i=grand u+k by rw [block,key]⟩

include even

theorem sleeping : (desk u g w origin routes).Sleeping sc (marker u w) (bank w routes) := by
  intro i mi idle
  change role u g w routes i=.idle at idle
  change i∈g.axes at mi
  cases eq : headKey w i with
  | none =>
    have m := freeBound v even mi eq
    have e : bank w routes i=Desk.pairRoster i := by rw [bank,eq]
    have p : marker u w ((desk u g w origin routes).s.g.block i)=none := (uncovered v even mi).mpr eq
    rw [e,p]
    exact ⟨(pairIdle v even mi eq idle).sleeping,.inl rfl,locus v even eq m⟩
  | some k =>
    have top := topAt v eq
    have e : bank w routes i=roster w routes k := by rw [bank,eq]
    have p : (desk u g w origin routes).s.g.block i=grand u+k := by
      change block u w i=_
      rw [block,eq]
    rw [e,p,markerTop v top]
    exact ⟨resting v reg top,(normalIdle eq).mp idle,budSpare v top.1,rfl⟩

theorem quiet : (desk u g w origin routes).Quiet (bank w routes) := by
  intro i mi idle j mj
  change role u g w routes i=.idle at idle
  change role u g w routes j=.idle
  cases eq : headKey w i with
  | none =>
    have h := freeBound v even mi eq
    have e : bank w routes i=Desk.pairRoster i := by rw [bank,eq]
    rw [e] at mj
    have same : j/2=i/2 := by
      rcases mj with rfl|hit
      · rfl
      exact (congrArg (·/2) (List.mem_singleton.mp hit)).trans (ForestLine.partner i).1
    rcases bareIdle (u:=u) (g:=g) (routes:=routes) ((byPair v even h same).trans eq) with off|yes
    · exact off
    exact False.elim (by have := (plainRole v even h same).mpr yes;rw [idle] at this;contradiction)
  | some k =>
    have top := topAt v eq
    have e : bank w routes i=roster w routes k := by rw [bank,eq]
    rw [e] at mj
    have key := (siteNamed v reg top mj).2
    exact (normalIdle key).mpr mj

theorem shield : Shield (desk u g w origin routes) (bank w routes) := by
  intro i j hit out
  change Touch g.M i j at hit
  change block u w i≠block u w j at out
  have mi : i∈g.axes := by
    rcases hit with left|right
    · exact List.mem_append_left _ (v.grounded.sparse.2 _ _ left).1
    exact List.mem_append_right _ (v.grounded.sparse.2 _ _ right).2
  cases eq : headKey w i with
  | none =>
    rcases bareIdle (u:=u) (g:=g) (routes:=routes) eq with idle|active
    · refine .inr ⟨idle,?_⟩
      intro x _ _ key
      change block u w x=block u w i at key
      have same := (cell v even eq (freeBound v even mi eq) x).mp key
      have bare := (byPair v even (freeBound v even mi eq) same).trans eq
      rw [bank,bare]
      change i=x ∨ i∈[mate x]
      rw [List.mem_singleton]
      unfold mate;omega
    exact .inl (decide_eq_true active)
  | some k =>
    obtain ⟨top,occ⟩ := (headKey_iff v).mp eq
    have ext : cabin w k j=false := Bool.eq_false_iff.mpr (fun h=>out (sameBlock v top.1 occ h))
    have site : (roster w routes k).site i :=
      (cabin_iff.mp occ).elim (fun h=>.inr (reg.cover k top i j h ext hit)) (.inl ·)
    refine .inr ⟨(normalIdle eq).mpr site,?_⟩
    intro x mx _ key
    change block u w x=block u w i at key
    have same := (blockAt v even mx (k:=k)).mp (key.trans ((blockAt v even mi).mpr eq))
    rw [bank,same]
    exact site

#print axioms sleeping
#print axioms quiet
#print axioms shield
end Reopen
end Exit
end PortChart

