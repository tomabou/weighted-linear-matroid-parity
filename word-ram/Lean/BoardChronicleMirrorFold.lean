import BoardChronicleMirrorStart
import PortLibraryFold
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open Reopen.Gauge.Stack (birth extend retained)
open Sweeper (Pass order sweep)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {i j k d t b x y r : Nat}
  {δ:Lex P} {xs : List Nat} {c : Cutout}

namespace Mirror
variable (q:Mirror s w routes)
include q

theorem bind (net : Network u s.desk s.mark w)
    (plan:s.desk.s.Plan c t b) (st:s.desk.s.before c=some r)
    (fr:s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Mirror (bindWord s c t b) (w.folder s.desk c t b) (extend s.desk w c routes) := by
  obtain ⟨ks,_,_,stem⟩:=w.pushNew st fr
  intro i j mi tag ne k mk eq rt
  rw [ks] at mk
  change Desk.Response.fuse.next s.desk c b s.mark ((s.desk.clip c t b).s.g.block i)=some j at tag
  rcases List.mem_cons.mp mk with fresh|old
  · subst k
    have same:j=b:=eq.trans stem
    rw [Reopen.Gauge.Stack.extend,ite_eq_left rfl,birth,List.mem_filter] at rt
    exact .inl ((plan.named (fun e=>ne (e.trans same.symm))).mpr (.inl (of_decide_eq_true rt.2)))
  have name:j=w.stalk k:=eq.trans (w.pushOld st t b old).2.2
  have diff:b≠j:=fun e=>fr.2.1 ((e.trans name).symm ▸ (net.stalk old).1)
  have sep:(s.desk.clip c t b).s.g.block i≠s.desk.s.tipKey c:=by
    intro e
    rw [e,Band.put st s.mark b] at tag
    exact diff (Option.some.inj tag)
  have live:i∈s.desk.shelf.axes:=by
    rcases Shelf.axisRead.mp mi with m|⟨_,p⟩
    · exact m
    change i=t ∨ i=b at p
    exact False.elim (sep (by change (s.desk.s.fold c t b).g.block i=_
                              simp only [Book.fold,ite_eq_left p]))
  have off:¬s.desk.s.activeKey c (s.desk.s.g.block i):=fun e=>sep ((Book.oldAxis fr live).2.trans ((plan.keyTest i).mpr e))
  have key:(s.desk.clip c t b).s.g.block i=s.desk.s.g.block i :=
    (Book.oldAxis fr live).2.trans (ite_eq_right off)
  simp only [key,Desk.Response.next,ite_eq_right (plan.away off),ite_eq_right off] at tag
  rw [retained old] at rt
  obtain ⟨nt,nb⟩:=Shelf.freed fr live
  rcases q i j live tag ne _ old name rt with active|⟨idle,sites⟩
  · exact .inl ((plan.named nb).mpr (.inr ⟨active,off⟩))
  refine .inr ⟨?_,?_⟩
  · change (s.desk.s.fold c t b).g.role i=.idle
    simp only [Book.fold,ite_eq_right (show ¬(i=t ∨ i=b) from _root_.not_or.mpr ⟨nt,nb⟩),ite_eq_right off,idle]
  intro x m now e
  obtain ⟨active,rest,_,held⟩:=Desk.LiveState.idleOrigin fr m now
  exact sites _ active rest (held.symm.trans (e.trans key))

theorem extended (c:Cutout) : Mirror s w (extend s.desk w c routes) := by
  intro i j mi mark ne k mk e rt
  rw [retained mk] at rt
  exact q _ _ mi mark ne _ mk e rt

theorem fuseAt (h:Station sc u s w) (hit:s.desk.meet=some (x,y))
    (same:s.desk.ancestorAt x=s.desk.ancestorAt y)
    (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork x y) t b)) :
    Mirror (s.fuseAt x y t b) (w.fuse s x y t b) (Reopen.Gauge.Stack.update s w routes) := by
  let c:=s.desk.indexedFork x y
  have live:=h.armed.ready.live
  have fork:=live.forkRead hit same
  have ok:=live.routed h.armed.ready.active hit fork
  rw [Reopen.Gauge.Stack.update,hit]
  change Mirror ⟨_,_,_⟩ (w.respond s.desk c t b (s.desk.route s.mark c)) (extend s.desk w c routes)
  change Mirror ⟨(s.desk.route s.mark c).apply s.desk c t b,
    (s.desk.route s.mark c).next s.desk c b s.mark,s.pool⟩ _ _
  cases dir:s.desk.route s.mark c with
  | fuse =>
    obtain ⟨r,st⟩:=h.plain.normal live fork (live.found hit).2.2
    exact q.bind h.escrow.toNetwork (live.book.plan (b:=live.family) rfl rfl fork (live.free fr)) st fr
  | scrub i r => exact (q.extended c).scrub i r
  | swing d r =>
    change s.desk.Admissible sc c (s.desk.route s.mark c) at ok
    rw [dir] at ok
    cases ok with | swing p _ _=>exact (q.extended c).swing h p.sends r

end Mirror

#print axioms Mirror.bind
#print axioms Mirror.fuseAt
end PortChart.Exit
