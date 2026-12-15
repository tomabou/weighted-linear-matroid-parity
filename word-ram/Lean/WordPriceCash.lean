import WordPriceCache
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardCalendar BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


theorem Window.tick (p : Window π M B s w) (f : π.Small A δ) :
    Window π (M+A) (B+2*A) (s.shift δ) (w.tick s.desk s.mark δ) := by
  have vel (i : Nat) : π.Small A (velocity s.desk s.mark δ i) := by
    have u (r : Role) : π.Small A (move r (0 : Lex P) δ) := by
      cases r <;> rw [move]
      · rw [show (0:Lex P)-δ= -δ by grind];exact f.neg
      · exact π.empty _
      rw [show (0:Lex P)+δ=δ by grind];exact f
    unfold velocity
    split
    · apply u
    split
    · apply u
    exact π.empty _
  exact ⟨fun i m => (p.raw i m).add (vel i),fun k m =>
    ((p.face k m).add ((vel _).add (vel _))).mono (by omega),fun i m => by
      change π.Small _ (move (s.desk.s.g.role i) (s.desk.s.g.h i) δ)
      let g := p.history i m
      cases s.desk.s.g.role i
      · exact g.sub f
      · exact g.mono (by omega)
      exact g.add f⟩

theorem afterAxes (h : Station sc u s w)
    (table : z.desk.shelf.Grounded (PortPivot.normalized u) u.rows (ends (graph u)))
    (esc : Escrow sc u z.desk z.mark (Station.forgetKey w k)) :
    z.desk.shelf.axes⊆s.desk.shelf.axes := by
  intro i m
  rcases List.mem_append.mp (esc.layout.order.mem_iff.mp m) with real|dum
  · exact realAxis h (table.part.mem_iff.mpr real)
  obtain ⟨pair,hit,member⟩ := ParityTight.ends_iff.mp dum
  obtain ⟨r,old,rfl⟩ := List.mem_map.mp hit
  obtain ⟨x,y⟩ := h.escrow.toNetwork.axes (List.mem_of_mem_erase old)
  rcases member with e|e
  · exact e.symm ▸ x
  exact e.symm ▸ y

theorem Raw.paid {q : Pocket F P} {routes : Nat→List Nat}
    (h : Station sc u s w) (len : w.cs.length≤n)
    (split : q.Split sc u (Station.forgetKey w k) routes t d)
    (p : Window π M B s w) :
    Raw π (M+n*B) q.result.front.desk q.result.book := by
  obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,skip,hot⟩ := split.detail
  have raw : Raw π M pre.desk (Station.forgetKey w k) := fun i m =>
    p.raw i (afterAxes h app.table app.escrow m)
  cases test : q.result.spent with
  | false =>
    rw [(skip test).1,(skip test).2.1]
    exact fun _ m => (raw _ m).mono (by omega)
  | true =>
    obtain ⟨_,_,fr,fold,bk,_⟩ := hot test
    rw [fold,bk]
    have smaller : (Station.forgetKey w k).cs.length≤n :=
      Nat.le_trans (List.erase_sublist.length_le) len
    have plan := app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    exact raw.folder (faceMove (Reprice.erase (u:=u)) p.face) smaller app.corner app.escrow plan fr

theorem Window.cash {storage : Nat→Nat→List Nat} {q : Pocket F P}
    {routes : Nat→List Nat} {l : Log F P}
    {old : RoundState sc u s w routes storage}
    (tr : old.Release l δ t d k q) (e : old.Trigger δ) (same : l.desk=s.desk)
    (len : w.cs.length≤n) (p : Window π M B s w) (f : π.Small A δ) :
    Window π (M+A+n*(B+2*A)+n*(B+2*A)) (B+2*A) q.result.front q.result.book := by
  have p' := p.tick f
  have r := Reissue.release tr e same
  have h := old.mounted.st.advance e.closed e.timed e.pos
  have ax := Raw.paid h len tr.split p'
  have q' := faceMove (Reprice.erase.trans (Reprice.retire tr.split)) p'.face
  refine ⟨fun _ m => (ax _ m).mono (by omega),q',?_⟩
  intro i m
  rcases r.heights i with fresh|update
  · rw [fresh];exact (ax _ m).mono (by omega)
  rw [update]
  exact (ax i m).sub (depthFee (w:=w.tick s.desk s.mark δ) len p'.face)

#print axioms Window.cash
end WordSize

