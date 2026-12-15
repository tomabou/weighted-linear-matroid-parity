import BoardEscortsFold
import BoardPositionSplit
import BoardPageNext
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open Reopen.Gauge.Stack (extend)
open ParityGuard ParitySenderTrack
namespace Escorts
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}


open Station (forgetKey)
open BoardCalendar PortPivot ParitySenderCuts
variable (old : Escorts w routes)

include old
theorem elsewhere (desk : Desk F P) (c : Cutout) :
    Escorts w (extend desk w c routes) :=
  shift old rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ m=>Stack.retained m)

theorem tick (s : Frontline F P) (δ:Lex P) :
    Escorts (w.tick s.desk s.mark δ) routes :=
  shift old rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)

theorem retired (a:Station sc u s w) (mk:k∈w.cs) (pay:w.falling s.desk s.mark k=true) :
    Escorts (forgetKey w k) routes := by
  intro j mj i l d e ne
  exact old j (List.mem_of_mem_erase mj) i l ((a.childAfter mk pay mj).mp d)
    ((a.childAfter mk pay mj).mp e) ne

theorem split {q : Pocket F P} (sides:q.Split sc u w routes t b) :
    Escorts q.result.book q.pages := by
  obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=sides.detail
  cases used:q.result.spent with
  | false =>
    obtain ⟨_,books,paths⟩:=cold used
    rw [books,paths]
    exact old
  | true =>
    obtain ⟨_,st,fr,_,books,paths⟩:=hot used
    rw [books,paths]
    exact folded (Archive.Frame.hot app) tree st fr old

theorem release {δ:Lex P} {q:Pocket F P}
    (a:Station sc u s w) (mk:k∈w.cs) (pay:w.falling s.desk s.mark k=true)
    (sides:q.Split sc u (forgetKey (w.tick s.desk s.mark δ) k) routes t b) :
    Escorts q.result.book q.pages :=
  split (w:=forgetKey (w.tick s.desk s.mark δ) k)
    (shift (retired old a mk pay) rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)) sides

variable (a : Station sc u s w)
include a
theorem fuseAt (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Escorts (w.fuse s i j t b) (Stack.update s w routes) := by
  let c := s.desk.indexedFork i j
  let v := a.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  rw [Stack.update,hit]
  unfold Books.fuse
  dsimp only
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,st⟩ := a.plain.normal v.live f (v.live.found hit).2.2
    exact folded (Archive.Frame.live a) f st fr old
  | scrub _ _ => exact elsewhere old s.desk c
  | swing _ _ _ => exact elsewhere old s.desk c

theorem next (e:s.next=some z) : Escorts (w.next s) (Stack.update s w routes) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m:s.desk.meet with
  | none =>
    rw [Stack.update,m]
    exact old
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · exact fuseAt old a m same (s.desk.fresh _)
    simp [same] at e

#print axioms release

end Escorts


#print axioms Escorts.next
end PortChart.Exit
