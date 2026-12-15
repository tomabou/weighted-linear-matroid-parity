import WordGaugeExterior
import WordGaugeDebit
import WordRelativeEvent
/-! Historical plus intercepts. Counting is across one actual debit
path; it does not prescribe how a dispatcher locates each changed row. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes)

def Retain (s v : Frontline F P) :=
  ∃d,∀i, s.desk.s.g.role i=.plus → i≠d → v.desk.s.g.role i=.plus

theorem keepRise (h : Station sc u s w) (g : s.desk.discover=some (i,j)) :
    Retain s (s.rising i j) := by
  let live := h.armed.ready.live
  obtain ⟨_,_,idle,_,hit⟩ := live.discovered g
  have on := (Shelf.places live.sparse hit).2
  exact ⟨0,fun _ px _=> (Desk.Discovery.off (x:=i) (p:=s.pool j)
    (live.idle _ on idle _ px)).1.trans px⟩

theorem keepJoin (h : Station sc u s w) (m : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Retain s (s.fuseAt i j t d) := by
  let v:=h.armed.ready.live
  have fork:=v.forkRead m same
  have plan:=v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  have ok:=v.routed h.armed.ready.active m fork
  unfold Frontline.fuseAt
  dsimp only
  generalize s.desk.route s.mark (s.desk.indexedFork i j) = op at ok ⊢
  cases ok with
  | fuse => exact ⟨0,fun _ pos _=>plan.retained v.book pos⟩
  | scrub => exact ⟨0,fun _ pos _=>pos⟩
  | @swing a r tr _ _ =>
    exact ⟨a,fun _ pos n => (Book.Turning.outside (tr.oldPort pos n)).trans pos⟩

theorem keepEdit (h : Station sc u s w) (e : s.next=some v) :
    Retain s v := by
  unfold Frontline.next at e
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases g : s.desk.discover with
    | none => simp [g] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [g,Option.some.injEq] at e
      subst v
      exact keepRise h g
  | some p =>
    obtain ⟨i,j⟩ := p
    simp only [m] at e
    split at e
    next same =>
      rw [←Option.some.inj e]
      exact keepJoin h m same (s.desk.fresh _)
    contradiction

theorem retain (p : Debit a D y E b) : Retain x.line y.line := by
  have h := a.state.mounted.st
  cases p.event with
  | edit e _ => exact keepEdit h e
  | join m same fr _ => exact keepJoin h m same fr
  | rise _ g => exact keepRise h g
  | pulse _ tr _ _ => exact ⟨0,fun i pos _=>by change x.pre.line.desk.s.g.role i=_;rw [tr.structural.1];exact pos⟩
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    have st := (a.before closed).state.mounted.st
    have ext := outside old evt same names
    let bud := RebuildMove.bud st.board.w k
    obtain ⟨_,rev⟩ := st.returning old.mature.1 old.mature.2.1
    refine ⟨bud,fun i px ne=>?_⟩
    have pi : x.pre.line.desk.s.g.role i=.plus := by rw [trail.structural.1];exact px
    have key : x.pre.line.desk.s.g.block i≠x.pre.line.desk.s.g.block bud :=
      fun eq=>ne ((rev.choose_spec.names i).mp ⟨pi,eq⟩)
    exact (ext i (st.armed.ready.live.live pi) key).2.trans pi

def plus (x : Sheet F P) := (axes x).filter (fun i=>x.line.desk.s.g.role i=.plus)
def birth (x y : Sheet F P) := (plus y).filter (fun i=>i∉plus x)
def offset (x : Sheet F P) (i : Nat) := x.line.desk.s.g.h i-x.line.desk.s.origin
def keys (x : Sheet F P) := (plus x).map (offset x)
def newKeys (x y : Sheet F P) := (birth x y).map (offset y)

theorem stableKey (p : Debit a D y E b) (mi : i∈plus x) :
    offset y i=offset x i := by
  obtain ⟨δ,m⟩ := WordRelative.event p.event
  unfold offset
  rw [m.origin,m.plus _ (_root_.of_decide_eq_true (List.mem_filter.mp mi).2)]
  grind only

theorem membership (h : Ready sc u x) :
    i∈plus x ↔ x.line.desk.s.g.role i=.plus := by
  refine ⟨fun m=>_root_.of_decide_eq_true (List.mem_filter.mp m).2,fun m=>?_⟩
  exact List.mem_filter.mpr ⟨h.state.mounted.st.armed.ready.live.live m,decide_eq_true m⟩

theorem generation (p : Debit a D y E b) : keys y ⊆ keys x ++ newKeys x y := by
  intro v m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  by_cases old : i∈plus x
  · rw [stableKey p old];exact List.mem_append_left _ (List.mem_map_of_mem old)
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mi,decide_eq_true old⟩))

theorem debitKey (p : Debit a D y E b) :
    (keys x).length+(newKeys x y).length≤(keys y).length+1 := by
  let stay := (plus x).filter fun i=>i∈plus y
  have nd : (plus x).Nodup := a.state.mounted.st.armed.ready.live.sparse.1.filter _
  have dy : (plus y).Nodup := p.after.state.mounted.st.armed.ready.live.sparse.1.filter _
  have together : (stay ++ birth x y).Nodup := by
    refine List.nodup_append.mpr ⟨nd.filter _,dy.filter _,?_⟩
    rintro i mi j mj rfl
    exact (_root_.of_decide_eq_true (List.mem_filter.mp mj).2 : i∉plus x) (List.mem_filter.mp mi).1
  have sub : stay ++ birth x y ⊆ plus y := by
    intro i m
    rcases List.mem_append.mp m with t|t
    · exact _root_.of_decide_eq_true (List.mem_filter.mp t).2
    exact (List.mem_filter.mp t).1
  obtain ⟨d,keep⟩:=retain p
  have small : plus x ⊆ d::stay := by
    intro i m
    by_cases eq:i=d
    · exact List.mem_cons.mpr (.inl eq)
    have y := (membership p.after).mpr (keep i ((membership a).mp m) eq)
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,decide_eq_true y⟩)
  have left:=ParityForecast.distinct_cost nd small
  have right:=ParityForecast.distinct_cost together sub
  rw [List.length_cons] at left
  rw [List.length_append] at right
  simp only [keys,newKeys,List.length_map];omega

#print axioms debitKey
#print axioms generation
end WordOrbit.Raw

