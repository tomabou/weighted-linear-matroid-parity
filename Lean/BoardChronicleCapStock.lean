import BoardChronicleCapFleet
import PortEpochFreshRange
import PortFreshLog
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
variable {k t d : Nat} {δ : Lex P}
open BoardCalendar BoardWalk
open Station (forgetKey)
variable {l z : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}
variable {a : RoundState sc u s w routes storage}
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

structure Pruned (l z:Log F P) : Prop where
  axes : z.desk.shelf.axes⊆l.desk.shelf.axes
  fresh : ∀i,i∉l.desk.shelf.axes→l.used i=false→z.used i=false

theorem Pruned.queue {W:Nat} {xs:List Nat} (v:Pruned l z)
    (stock:PortFreshLog.Ready W l xs) : PortFreshLog.Ready W z xs := by
  refine ⟨stock.once,?_,stock.room,fun _ m=>stock.high _ (v.axes m)⟩
  intro i hi
  obtain ⟨a,b,c,d⟩:=stock.unused _ hi
  exact ⟨fun m=>a (v.axes m),fun m=>b (v.axes m),v.fresh _ a c,v.fresh _ b d⟩

theorem Pruned.cascade (v:Pruned l z) {r:Nat} {q:Tiles} {pool:Nat→Roster} {xs:Legs} :
    Pruned l (Log.cascade q pool z r xs) := by
  refine ⟨?_,fun i mi hi=>Log.keepFresh (fun h=>mi (v.axes h)) (v.fresh i mi hi)⟩
  rw [(Log.chart (s:=z) (r:=r) (q:=q) (pool:=pool) (xs:=xs)).1]
  exact v.axes

theorem Pruned.start {b:RebuildLive.State F (Lex P)} {m:k∈b.w.keys} {g p:Nat}
    (cal:Calibration (l.before b δ) b k r g m sc δ) {xs:Legs} {q:Tiles} {pool cells:Nat→Roster} :
    Pruned l (((l.settle b δ).openNow b k m q pool r p xs).shade cells) := by
  let u:=l.settle b δ
  let z:=u.expand b k m (fun i=>u.offset+q.key i) (fun i=>u.offset+q.key (2*i))
  let next:=z.rebind {z.desk with s:={z.desk.s with
    prev:=fun i=>(u.desk.s.prev i).map (Book.reroute (RebuildMove.bud b.w k) p)
    depth:=fun i=>u.desk.s.depth i*(xs.length+1)}}
  have pre:Pruned l next:=by
    have eq:next.desk.shelf.axes.Perm (RebuildRetire.retired b k m).w.panel :=
      RebuildRep.concat (s:=RebuildRetire.retired b k m) cal.part
    refine ⟨?_,?_⟩
    · intro i hi
      exact cal.chart.axes.mem_iff.mpr (RebuildBorderShape.insidePanel cal.br.toExt (eq.mem_iff.mp hi))
    intro i mi hi
    change (l.used i || decide (i∈l.desk.shelf.axes))=false
    rw [hi,decide_eq_false mi];rfl
  have done:=pre.cascade (r:=r) (q:=q) (pool:=pool) (xs:=xs)
  exact ⟨done.axes,done.fresh⟩

def Stump (l:Log F P) (t d:Nat) (q:Pocket F P) :=
  ∃z,Pruned l z ∧ ((q.result.spent=false ∧ q.result.log=z) ∨
    (q.result.spent=true ∧ ∃c,q.result.log=z.fold c t d))

theorem Pruned.put (v:Pruned l z) {ms:Nat→Option Nat} {pool:Nat→Roster}
    {xs:Legs} {kids:List Nat} {p:Nat} :
    Stump l t d (Pocket.put z ms pool w kids xs r p t d routes) := by
  refine ⟨z,v,?_⟩
  unfold Pocket.put Settlement.done
  split
  · exact .inr ⟨rfl,_,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem RoundState.Release.stump (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk) : Stump l t d q := by
  have stock:=a.mounted.stock
  obtain ⟨_,_,_,cal⟩:=a.mounted.st.paidRefresh same stock.cab stock.vault stock.prior
    event.closed event.timed event.pos old.mature.1 old.mature.2.1 old.mature.2.2
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [←take]
  unfold Station.withPages
  exact Pruned.put (Pruned.start cal)

#print axioms Pruned.queue
#print axioms RoundState.Release.stump
end PortChart.Exit

