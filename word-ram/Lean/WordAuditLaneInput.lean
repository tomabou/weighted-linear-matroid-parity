import WordAuditLaneDual
namespace WordAudit.Pairs.Lane
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Native.Low32 Lean.Grind
open WordWide (lit)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (Lines index)
open PeelArray (Block)
set_option maxHeartbeats 960000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc v p i j k N q r z y:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {H Y:File b} {prog:List Code}
  {a d:Expr} {m n:Int} {xs:List Nat}

open ParityCode ForestLine.Executable BoardWalk
open PortChart.Exit.Doorway.Resident (Panel)
open WordRAM.FieldCPU (Start)
open WordRAM.FieldCPU.Arena (Shown liftTape pinned)
open StencilPort (header)
open RollCode (Tape pack)
open StencilRelink (Buffer)
variable {P:Type} {s:Frontline F P} {name:Nat→Nat} {Q₀:Tiles}
    {X:Tape F} {ctrl:Ctrl F P} {tab:TensorBlocks.Table}
    {D n₀ W:Nat} {S:FiveStore.Store F} {u:Input F P}
    {ys:List Nat}

theorem proper (flags:Flags H.main N s name (visible Q₀)):Proper H.main N:=by
  intro i hi
  by_cases e:get H.main .gram 8 26 i=0
  · omega
  obtain ⟨_,_,_,_,v⟩:=(flags.property _ hi _ e).mp rfl
  unfold mark at v
  split at v <;> omega

theorem inside (h:Block (index σ) p xs) (lo:p≤i) (hi:i<p+xs.length) :index σ i∈xs:=by
  induction xs generalizing p with
  | nil =>simp at hi;omega
  | cons x xs ih =>
    by_cases eq:i=p
    · subst i
      exact List.mem_cons.mpr (.inl h.1)
    exact List.mem_cons_of_mem _ (ih h.2 (by omega) (by rw [List.length_cons] at hi;omega))

theorem Dual.input (a:Dual σ τ p N xs ys) (bound:xs.length+ys.length≤N) (tags:∀i∈xs++ys,i<N)
    (low:26<header tab) (le:header tab≤D) (place:p=D+60*N) (big:2≤N)
    (high:p+2*N≤X.ix (header tab+1))
    (shown:Shown C ctrl tab N D X σ n₀)
    (amt:X.ix (header tab+1)≤n₀) (space:Small b n₀) :
    PortPeelABI.Input tab N D p xs ys (liftTape X τ) ∧
    Shown C ctrl tab N D X τ n₀:=by
  have span:Small b (p+2*N):=space.down (by omega)
  have eq (i:Nat) (small:i≤p+2*N):(liftTape X τ).ix i=index τ i:=ite_eq_left (span.down small)
  have headerKept (i:Nat) (si:Small b i) (fixed:pinned tab N D X i):index τ i=X.ix i:=by
    have h:=fixed
    unfold pinned at h
    exact (a.keep i si (by omega) (by omega) (by omega)).trans (shown.keep i si fixed)
  refine ⟨⟨by unfold StencilPivotCursor.key;omega,?_,?_,?_,?_,?_,?_⟩,
    ⟨headerKept,a.data.trans shown.data,a.out.trans shown.out,?_⟩⟩
  · rw [eq _ (by omega),headerKept _ (space.down (by omega)) (by unfold pinned;omega)]
    exact high
  · exact (eq _ (by omega)).trans a.start
  · exact (eq _ (by omega)).trans a.part
  · exact (eq _ (by omega)).trans a.last
  · exact a.left.copy (fun _ _ _=>eq _ (by omega))
  · exact a.right.copy (fun _ _ _=>eq _ (by omega))
  intro i si
  by_cases r:i=11 ∨ i=24 ∨ i=25 ∨ i=26
  · have:=a.start
    have:=a.part
    have:=a.last
    have:=a.low
    rcases r with rfl|rfl|rfl|rfl <;> omega
  by_cases tiny:i<p ∨ p+xs.length+ys.length≤i
  · rw [a.keep _ si (by omega) (by omega) tiny]
    exact shown.low i si
  have m:=inside (i:=i) (Block.join a.left a.right) (by omega) (by rw [List.length_append];omega)
  have:=tags _ m
  omega

#print axioms Dual.input
end WordAudit.Pairs.Lane
