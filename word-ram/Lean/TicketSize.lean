import TicketCuts

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The only possible replacement keys are the two arm roots (when
wrapped) and the unique immediate gate (when the child is used). -/
namespace TicketSize
open Lean.Grind ParityCode ParityBud ParityGuard ParityCollision ParityExplore
  ParitySenderPair ParitySenderTrack ImmReady ParityPriceMotion ParityOptimal

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

theorem tailMiss {l : Nat} (hl : l ∈ cuts u w.t) {v y : Nat} {xs : List Nat}
    (h : Way w.p.units v xs y) : pop (w.p.dual.S l) (tail w.p.atlas xs) = 0 := by
  let r := ready u sc w.h.1 w.h.2.2.2 w.m
  rw [w.hit.members,ImmSpeed.old u r l hl]
  induction h with
  | last => rfl
  | @next v z zs y sz p _ ih =>
    rw [w.hit.prev,QuadTicket.block w sz] at p
    obtain ⟨_,ns,eq,_⟩ := w.h.2.2.2.law.ok _ _ p
    have ne : z/2 ≠ l := by
      intro q
      rw [q] at ns
      exact Bool.false_ne_true (ns.symm.trans (enabled u w.t l hl).2)
    rw [tail_step,arm,pop_append,pop_append,ih,Nat.add_zero]
    have g := r.off l hl (ImmData.gate w.z) (by simp)
    have a := r.off l hl (ImmData.child w.z) (by simp)
    have d := r.off l hl (D u) (by simp)
    have t := r.off l hl (T u) (by simp)
    have z₀ : S l z = false := by simp [S,ne]
    have y₀ : S l (w.z.forest.gate (z/2)) = false := by simp [S,eq,ne]
    rw [w.hit.inlet,w.hit.outlet,ImmAtlas.input,ImmAtlas.output]
    split <;> split <;> simp [pop,g,a,d,t,z₀,y₀]

theorem armRoot {l i : Nat} (hl : l ∈ cuts u w.t) (s : w.p.g.role i = .plus) :
    pop (w.p.dual.S l) (ParitySenderTrack.run w.p.atlas i) ≠ 0 ↔
      root w.p.units i = l := by
  obtain ⟨p,h⟩ := generated w.p.units s
  have sv := start h
  rw [ParitySenderTrack.run,arm,pop_append,tailMiss w hl h,Nat.add_zero,root,QuadTicket.block w sv]
  rw [w.hit.prev,QuadTicket.block w sv] at p
  have d := ImmData.actual u sc w.h.1 w.h.2.2.2 w.m
  have ne : (track w.p.units i).1 ≠ ImmData.child w.z := by
    intro q
    rw [q,← d.together,d.parent] at p
    contradiction
  rw [w.hit.outlet,ImmAtlas.output,if_neg ne,w.hit.members,
    ImmSpeed.old u (ready u sc w.h.1 w.h.2.2.2 w.m) l hl]
  simp [pop,S]

variable {i j : Nat}

theorem count (f : meet w.p = some (i,j)) (diff : root w.p.units i ≠ root w.p.units j) :
    (ParityBare.visited w.p (path w.p.atlas i j)).length =
    (if root w.p.units i ∈ cuts u w.t then 1 else 0) +
    (if root w.p.units j ∈ cuts u w.t then 1 else 0) +
    (if i = ImmData.child w.z ∨ j = ImmData.child w.z then 1 else 0) := by
  obtain ⟨⟨_,si,sj⟩,_,_⟩ := ParitySenderScan.found _ _ (dis w.hit.valid) f
  let L := path w.p.atlas i j
  let pick := fun l => decide (¬ w.p.dual.q l ≤ 0 ∧ pop (w.p.dual.S l) L ≠ 0)
  have mem (l : Nat) : pick l = true ↔ pop (w.p.dual.S l) L ≠ 0 := by
    have := TicketCuts.positive w l
    simp only [pick,decide_eq_true_eq]
    grind
  let roots := [root w.p.units i,root w.p.units j]
  let live := fun l => decide (l ∈ cuts u w.t)
  have eq : ((cuts u w.t).filter pick).Perm (roots.filter live) := by
    apply ParityInitBest.rearrange ((nodup u w.t).filter _)
      ((show roots.Nodup by simp [roots,diff]).filter _)
    intro l
    simp only [List.mem_filter,mem,live,decide_eq_true_eq,roots,List.mem_cons,List.not_mem_nil]
    by_cases hl : l ∈ cuts u w.t
    · have x := armRoot w hl si
      have y := armRoot w hl sj
      unfold L path
      rw [pop_append]
      grind
    simp [hl]
  have n : ((cuts u w.t).filter pick).length =
      (if root w.p.units i ∈ cuts u w.t then 1 else 0) +
      (if root w.p.units j ∈ cuts u w.t then 1 else 0) := by
    rw [eq.length_eq]
    unfold roots live
    by_cases a : root w.p.units i ∈ cuts u w.t <;>
      by_cases b : root w.p.units j ∈ cuts u w.t <;> simp [a,b]
  have gate : pick (ImmData.gate w.z / 2) = true ↔
      i = ImmData.child w.z ∨ j = ImmData.child w.z := by
    rw [mem]
    refine ⟨fun a => Classical.byContradiction (fun h => a (TicketCuts.untouched w f h)),?_⟩
    intro h nil
    apply (ParityTight.zero _).mp nil _ ((TicketSplit.used w f).mpr h)
    rw [w.hit.members]
    simp [ImmDual.sets,ImmDual.inside]
  change (w.p.dual.cs.filter pick).length = _
  rw [w.hit.cuts,List.filter_cons]
  simp only [gate]
  split <;> simp [n]

theorem upper (f : meet w.p = some (i,j)) (diff : root w.p.units i ≠ root w.p.units j) :
    (ParityBare.visited w.p (path w.p.atlas i j)).length ≤ 3 := by
  rw [count w f diff]
  split <;> split <;> split <;> decide

#print axioms tailMiss
#print axioms armRoot
#print axioms count
#print axioms upper
end TicketSize
