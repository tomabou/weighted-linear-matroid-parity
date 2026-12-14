import LocalReflect
/-! Continue growth from the actual reflected signs after a splice,
not from blank labels. Negative zero children still restart the scan. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)

def continueGrowth (w : Work s rs H d) (nd : rs.Nodup) : Result sc s rs H := by
  let st := LocalGrowth.stage sc (budget s.w H d) w (Nat.le_refl _)
  have eqrs := (growthOnly st.program st.grafts).1
  have nd' : st.program.queue.Nodup := by rw [eqrs]; exact nd
  apply LocalProgram.prepend st.program
  match n : negative st.program.finish H st.final.σ with
  | none => exact LocalDriver.handle sc st.work nd' n st.stopped
  | some k =>
    have hk : k ∈ children st.program.finish.w H := List.mem_of_find?_eq_some n
    have cond := List.find?_some n
    have zero : st.program.finish.p.q k = 0 := (_root_.of_decide_eq_true cond).1
    let c : Cmd st.program.finish st.program.queue :=
      .retire k ((layer st.work).known hk) zero
    let order : c.Order sc := retireChild st.work hk zero
    have eq : c.remaining = st.program.queue := List.erase_of_not_mem (notQueued st.work hk)
    let after : Work (c.perform sc) c.remaining H empty :=
      ⟨(advanceOne sc st.work.active c order).1,st.work.numbered,by rw [eq]; exact st.work.queued,
       fun _ m => st.work.first _ (subset c m),st.work.positive,initial _ _⟩
    exact before c order (LocalDriver.run sc after (by rw [eq]; exact nd'))

variable (e : Entrance s rs H d) (nd : rs.Nodup)

def next := continueGrowth sc (resume e sc) nd

theorem checkedNext {T : Type} {A : T → Nat → F} {rows : List T} {B N : List Nat}
    {K : Nat → Nat → F} (h : BT1 s A rows B N K) (axis : Axis s B N)
    (all : ∀ J ∈ rs, Known s J) :
    let p := (next sc e nd).program
    let b := p.finish
    Active b p.queue ∧ Terminated b p.queue H ∧ BT1 b A rows B N (coeff p (coefficients e K)) ∧
      Axis b B N ∧ (∀ i ∈ ends s.w.G, b.p.a i = s.p.a i) ∧
      ∀ J ∈ p.queue, Known b J ∧
        ∀ v ∈ ends b.w.G, b.w.S J v = true → ∃ X Y, Live b J v X Y ∧
          RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0 := by
  let p := (next sc e nd).program
  have a := active e sc
  obtain ⟨valid,r,_⟩ := checked a p
  have k : ∀ J ∈ rs, Known (result e) J := fun _ m => covered e m (all _ m)
  refine ⟨valid,terminated sc (next sc e nd),finalRep p a (representation e h),
    finalAxis p (supports e axis),?_,?_⟩
  · intro i m
    exact ((RebuildRep.history r (representation e h)).2 _ m).trans (realPrice e m)
  intro J m
  exact ⟨RebuildFamily.known r (k _ (still p m)),localWitnesses a p k J m⟩

#print axioms checkedNext

end LocalSplice
