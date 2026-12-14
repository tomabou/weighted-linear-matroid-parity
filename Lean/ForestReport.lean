import ForestAnchor

/-!
The complete log up to and including the second collision. The
nonterminal events have distinct receiver lines, still have their
tight physical parent contacts at the end, and account exactly for
the number of idle lines removed. The number of events is not a
RAM instruction count.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}

namespace Executable
def duration [IntModule P] (e : Tick P) : Lex P := e.delay.getD 0
def arrivals (es : List (Tick P)) := es.map fun e => e.j/2
end Executable

namespace Post
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {s a : Pulse P}
  {c : Choice} {e : Tick P} {b : Capture P} {i g j : Nat} {δ : Lex P}

theorem Trial.time {d : Option (Lex P)} (tr : q.Trial s d a) :
    a.time = s.time + d.getD 0 ∧ ∀ t, d = some t → 0 < t := by
  cases tr with
  | now => simp; grind
  | rise d =>
    constructor
    · rfl
    intro r e
    cases e
    exact d.positive

#print axioms Trial.time

namespace Trail
variable (tr : q.Trail s b)
include tr

theorem outcome (ch : q.Chronicle c s) :
    q.Chronicle c b.state ∧ q.Hit b.state b.i b.j ∧ b.j ∈ b.state.R := by
  induction tr with
  | finish _ step hit live => exact ⟨step.continueFrom ch,hit,live⟩
  | more _ step hit idle _ ih => exact ih (.attach (step.continueFrom ch) hit idle)

theorem count :
    b.log.length + b.state.L.length = s.L.length + 1 ∧
    s.R.length + b.log.length = b.state.R.length + 1 := by
  induction tr with
  | @finish s a e step _ _ =>
    simp only [List.length_cons,List.length_nil,step.sizes.1,step.sizes.2]
    exact ⟨Nat.add_comm _ _,trivial⟩
  | @more s a e step _ idle b _ ih =>
    have pos := List.length_pos_of_mem idle
    simp only [prepend,List.length_cons,Executable.attach,List.length_erase_of_mem idle] at ih ⊢
    rw [step.sizes.1,step.sizes.2] at ih
    rw [step.sizes.2] at pos
    omega

theorem elapsed :
    b.state.time = s.time + (b.log.map duration).sum ∧
    ∀ e ∈ b.log, ∀ t, e.delay = some t → 0 < t := by
  induction tr with
  | finish e step _ _ =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.mem_singleton,forall_eq,AddCommMonoid.add_zero]
    exact step.time
  | @more s a e step _ _ b _ ih =>
    refine ⟨?_,?_⟩
    · change b.state.time = s.time + ((e::b.log).map duration).sum
      have ih₁ : b.state.time = a.time + (b.log.map duration).sum := ih.1
      rw [ih₁,List.map_cons,List.sum_cons,step.time.1,duration]
      grind
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact step.time.2
    exact ih.2 j m

theorem parents (ch : q.Chronicle c s) :
    ∃ es d, b.log = es ++ [⟨d,b.i,b.j⟩] ∧
      (arrivals es).Nodup ∧ arrivals es ⊆ s.L ∧
      ∀ e ∈ es, q.Anchor b.state e.i e.j := by
  induction tr with
  | finish e _ _ _ => exact ⟨[],e.delay,rfl,.nil,by simp [arrivals],by simp⟩
  | @more s a e step hit hg b tail ih =>
    have p := step.continueFrom ch
    obtain ⟨es,d,out,nd,subset,arcs⟩ := ih (.attach p hit hg)
    refine ⟨e::es,d,?_,?_,?_,?_⟩
    · change e::b.log = (e::es) ++ _
      rw [out,List.cons_append]; rfl
    · rw [arrivals,List.map_cons,List.nodup_cons]
      exact ⟨fun h => (p.market.pattern.nodup.mem_erase_iff.mp (subset h)).1 rfl,nd⟩
    · intro k mk
      rw [←step.sizes.2]
      rcases List.mem_cons.mp mk with rfl|m
      · exact hg
      exact List.erase_subset (subset m)
    intro k mk
    rcases List.mem_cons.mp mk with rfl|m
    · exact (anchor p.market hit hg).through (b:=b) tail
    exact arcs k m
#print axioms outcome
#print axioms count
#print axioms elapsed
#print axioms parents

end Trail

structure Collision (q : Post w) (c : Choice) (b : Capture P) : Prop where
  path : q.Trail (Executable.start u t z c) b
  chronicle : q.Chronicle c b.state
  hit : q.Hit b.state b.i b.j
  pair : b.j ∈ b.state.R
  positive : 0 < b.state.time
  elapsed : b.state.time = (b.log.map duration).sum
  account : b.log.length + b.state.L.length = q.result.2.length + 1
  linear : b.log.length ≤ slot u + 1
  parents : ∃ es d, b.log = es ++ [⟨d,b.i,b.j⟩] ∧
    (arrivals es).Nodup ∧ arrivals es ⊆ q.result.2 ∧
    ∀ e ∈ es, q.Anchor b.state e.i e.j

theorem resultAt (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (tr : q.Trail (Executable.start u t z c) b) : q.Collision c b := by
  have ch := Chronicle.seed v h
  obtain ⟨f,hit,pair⟩ := tr.outcome ch
  have co := tr.count.1
  rw [startEq h] at co
  refine ⟨tr,f,hit,pair,f.before hit,?_,co,?_,?_⟩
  · have a := tr.elapsed.1
    change b.state.time = 0 + _ at a
    grind
  · have m := (q.finish v).1
    have le := ParityDefect.subset_bound (B:=ids u)
      (Pattern.seed m).nodup (fun _ h => (passive m _ h).1)
    rw [ids,List.length_range] at le
    change b.log.length + b.state.L.length = q.result.2.length + 1 at co
    unfold slot
    omega
  obtain ⟨es,d,log,nd,subset,arcs⟩ := tr.parents ch
  rw [startEq h] at subset
  exact ⟨es,d,log,nd,subset,arcs⟩
#print axioms resultAt

end Post

namespace Executable
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}

theorem secondCollision (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, ∃ b,
      Readout (select u z) q ∧ q.Physical ∧ second u sc t z = some b ∧
      q.Collision (select u z) b := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨w,q,c,p⟩ := computes run
  let s := Executable.start u t z (select u z)
  obtain ⟨b,r,tr⟩ := Post.total h.1.1 c (mergeEven run) h.1.2.1 (s.L.length+1)
    (.seed h.1.1 c) (Nat.lt_succ_self _)
  exact ⟨w,q,b,c,p,r,Post.resultAt h.1.1 c tr⟩
#print axioms secondCollision

end Executable
end ForestLine
