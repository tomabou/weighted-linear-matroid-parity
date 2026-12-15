import WordGaugeHistory
import WordClockDispatch
import WordAuditScan
namespace WordClockMin
open WordOrbit WordOrbit.Raw WordOrbit.Address
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open ParityGuard (advance)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}
  {g : Nat × Nat} {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}


/-- No field support appears in this potential. The second coordinate
includes every present endpoint (even minus and hidden ones). -/
def live (x : Sheet F P) :=
  (FiveScan.grid (plus x) (axes x)).filter (fun g => decide (¬ hgt x g.1+hgt x g.2 ≤ 0))

theorem member : g∈live x ↔ g.1∈plus x ∧ g.2∈axes x ∧ 0<hgt x g.1+hgt x g.2 := by
  rw [live,List.mem_filter,FiveScan.inside,decide_eq_true_eq]
  grind only

def misses (x : Sheet F P) (b : Bill) :=
  if b.ticks=1 then (FiveScan.run (task x.pre)).misses else []

structure Law (x y : Sheet F P) (b : Bill) : Prop where
  nd : (misses x b).Nodup
  live : misses x b ⊆ WordClockMin.live x
  size : b.ticks=1 → (task x.pre).xs.length=(axes x).length
  after : ∀ g∈WordClockMin.live y, g.1∈plus x → g.2∈axes x →
      g∈WordClockMin.live x ∧ g∉misses x b

def Flat (s v : Frontline F P) :=
  ∀ i∈s.desk.shelf.axes, v.desk.s.g.h i=s.desk.s.g.h i

theorem flatJoin (s : Frontline F P)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t d)) (ev : Desk.Response) :
    ∀ i∈s.desk.shelf.axes, (ev.apply s.desk c t d).s.g.h i=s.desk.s.g.h i := by
  cases ev with
  | scrub | swing => exact fun _ _ => rfl
  | fuse => exact fun _ m => (Book.oldAxis fr m).1

theorem flatEdit (step : s.next=some v) : Flat s v := by
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst v
      exact fun _ _ => rfl
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst v
      exact flatJoin s (s.desk.fresh _) (s.desk.route s.mark (s.desk.indexedFork i j))
    simp [eq] at step

theorem edits (p : Flat x.line y.line) : Law x y .edit := by
  refine ⟨List.nodup_nil, List.nil_subset _,by simp [Bill.edit],?_⟩
  intro g gy l r
  refine ⟨member.mpr ⟨l,r,?_⟩,by simp [misses,Bill.edit]⟩
  have s := (member.mp gy).2.2
  unfold hgt at s
  rw [p _ (List.mem_filter.mp l).1,p _ r] at s
  exact s

theorem temporal (a : Ready sc u x) (h : b.ticks=1)
    (pre : x.pre.line.desk.s=x.line.desk.s) (same : axes x.pre=axes x)
    (nn : 0<δ) (time : x.pre.time sc=some δ)
    (post : ∀ j∈axes x.pre,j∈axes y → hgt y j ≤ (advance (task x.pre).g δ).h j) :
    Law x y b := by
  have eq : misses x b=(FiveScan.run (task x.pre)).misses := by rw [misses,ite_eq_left h]
  have nod : (task x.pre).xs.Nodup := by
    change (axes x.pre).Nodup;rw [same];exact a.state.mounted.st.armed.ready.live.sparse.1
  have r : (FiveScan.run (task x.pre)).time=some (δ+δ) := by
    rw [Sheet.time,Desk.timed,Desk.fast,(FiveScanFast.agree _).1,Option.map_eq_some_iff] at time
    obtain ⟨t,v,rfl⟩ := time
    rw [halves];exact v
  have prior (i : Nat) : (task x.pre).g.h i=hgt x i := by
    change x.pre.line.desk.s.g.h i=_
    rw [pre]
  have rp (i : Nat) : (task x.pre).g.role i=role x i := by
    change x.pre.line.desk.s.g.role i=_
    rw [pre]
  constructor
  · rw [eq];exact (FiveScan.skipped _ nod).1
  · rw [eq]
    intro g mg
    have v := ((FiveScan.skipped _ nod).2 _ mg).1
    refine member.mpr ⟨(membership a).mpr ((rp g.1).symm.trans v.plus),?_,?_⟩
    · rw [←same];exact v.right
    rw [←prior,←prior];exact v.positive
  · intro _;exact congrArg List.length same
  intro g gy l rj
  obtain ⟨ll,rr,p⟩ := member.mp gy
  have one := post _ (same.symm ▸ (List.mem_filter.mp l).1) (List.mem_filter.mp ll).1
  have two := post _ (same.symm ▸ rj) rr
  have pp : (task x.pre).g.role g.1=.plus := by rw [rp];exact (membership a).mp l
  have le := FiveScanOuter.nonincrease (task x.pre).g (y:=g.2) pp (Std.le_of_lt nn)
  refine ⟨member.mpr ⟨l,rj,?_⟩,?_⟩
  · rw [←prior,←prior];grind only
  intro bad
  have := FiveScan.spent _ nod (eq ▸ bad) r
  grind only

theorem law (p : Debit a D y E b) : Law x y b := by
  cases p.event with
  | edit step _ => exact edits (flatEdit step)
  | @join i j t d _ _ _ fr _ =>
    exact edits (flatJoin x.line fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j)))
  | rise => exact edits (fun _ _ => rfl)
  | pulse _ trail _ pay =>
    obtain ⟨e,_,_,s,_⟩ := trail.structural
    exact temporal a rfl e s pay.event.pos pay.event.timed (fun _ _ _ => Std.le_refl _)
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    obtain ⟨e,_,_,s,_⟩ := trail.structural
    apply temporal a rfl e s evt.pos evt.timed
    intro j m n
    have bound := old.edits.soft.2 j
    change j∈l.desk.shelf.axes → j∈q.result.front.desk.shelf.axes →
      q.result.front.desk.s.g.h j ≤ (advance l.desk.s.g δ).h j at bound
    rw [same] at bound
    exact bound m n

#print axioms law
end WordClockMin
