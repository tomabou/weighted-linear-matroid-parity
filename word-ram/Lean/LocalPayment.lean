import LocalProgram
/-! Assemble the full deterministic next state on a closed boundary.
Exact ties exhaust the parent. Otherwise the specific event pair,
with the same signs, really is a positive-positive collision on the
new feasible chart. -/
namespace LocalPayment
open Lean.Grind ParityBud ParityCode RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan RebuildSelect
  RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory RebuildProgram
  RebuildEvent RebuildForced LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P] [DecidableEq F]
  [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {s : State F P} {rs : List Nat} {H k r y i j : Nat} {d : Scores} (sc : Scalars P)

omit [DecidableEq F] [DecidableEq P] [DecidableLE P] in
theorem positivePoint (w : Work s rs H d) (c : Closed s H (children s.w H) d.a d.σ)
    (hi : i ∈ s.w.panel) (p : positive s.w H (children s.w H) i) :
    s.w.S H i = true ∧ sign s.w H d i = 1 := by
  have all : ∀ v ∈ ends s.w.G, s.w.S H v = true → 1 ≤ sign s.w H d v :=
    fun _ m inside => force w.active.valid w.positive c
      ((w.active.pending _ w.queued).2 _ m inside)
  obtain ⟨x,b⟩ := positiveRole (layer w) w.scores.bare all hi p
  have small := (signBound (layer w) w.scores hi x).2
  change 1 ≤ sign s.w H d i at b
  exact ⟨x,by omega⟩

omit [DecidableEq P] in
theorem occurrence (w : Work s rs H d) (c : Closed s H (children s.w H) d.a d.σ)
    (e : winner sc s H (children s.w H) = some (i,j)) :
    let b := advance sc s H (children s.w H)
    0 < b.p.q H ∧ Reached b H d i j ∧ sign b.w H d j = 1 := by
  have hit := (tick sc w.active.valid w.positive c (w.active.pending _ w.queued).2).2.2.2.2.2.1
  rw [e,Event] at hit
  obtain ⟨pos,nz,crit,eq⟩ := hit
  obtain ⟨x,y⟩ := w.active.valid.support i j nz
  obtain ⟨inside,p⟩ := positivePoint w c x crit.1
  obtain ⟨inside',q⟩ := positivePoint w c y crit.2.1
  exact ⟨pos,⟨p,.inr q,inside,inside',⟨.inl nz,eq⟩,crit.2.2⟩,q⟩

def pay (w : Work s rs H d) (nd : rs.Nodup)
    (n : negative s H d.σ = none) (z : hit s H d.a d.σ = none) :
    Result sc s rs H := by
  let ks := children s.w H
  let c : Cmd s rs := .pay H d.a d.σ w.queued w.positive w.scores.bare n z
  let order : c.Order sc := fun _ m => w.first _ m
  have closure := closed w.active.valid (laminar w.active.toHealthy)
    w.active.occupied (layer w).root w.scores.bare n z
  let b := c.perform sc
  have active := (advanceOne sc w.active c order).1
  match e : winner sc s H (children s.w H) with
  | none =>
    have event := (tick sc w.active.valid w.positive closure
      (w.active.pending _ w.queued).2).2.2.2.2.2.1
    rw [e,Event] at event
    let hk : H ∈ b.w.keys := (layer w).root
    let del : Cmd b rs := .retire H hk event
    have legal : del.Order sc := by
      intro J m
      obtain ⟨ne,hj⟩ := nd.mem_erase_iff.mp m
      exact ⟨ne.symm,(w.first J hj).imp_left (fun t => ⟨ne.symm,t⟩)⟩
    exact ⟨.cons c order (.cons del legal (.done _ _)),
      .finished nd.not_mem_erase b.w.unique.not_mem_erase⟩
  | some (i,j) =>
    have h := occurrence sc w closure e
    let work' : Work b rs H d :=
      ⟨active,w.numbered,w.queued,w.first,h.1,w.scores⟩
    exact ⟨.cons c order (.done _ _),.meet d i j work' h.2.1 h.2.2⟩

#print axioms positivePoint
#print axioms occurrence

end LocalPayment
