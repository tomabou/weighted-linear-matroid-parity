import PortChartMotionQuiet

/-! Closure of the movement-ready local invariant under every same-clock response. No source fold or absent-mark case is dropped. The optional all-forward property propagates from single-port launch and rules out a cap before the first augmentation. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
variable {s z : Frontline F P} {response : Response}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableLE P] in
theorem applied (h : Network u a mark w) (z : Ports a mark w) (p : Plain u a mark)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (v : a.LiveState sc) (hit : a.meet=some (i,j)) (f : Fork v.family i j c)
    (fresh : a.shelf.Fresh (a.tag c t b)) (route : a.route mark c=response)
    (legal : a.Admissible sc c response) :
    let post := response.apply a c t b
    let tags := response.next a c b mark
    Ports post tags (w.respond a c t b response) ∧ Plain u post tags ∧
      (Forward a mark→Forward post tags) := by
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := p.normal v f (v.found hit).2.2
    have plan := v.book.plan (b:=v.family) rfl rfl f (v.free fresh)
    have after := (v.clipped (u:=v.family) rfl rfl f hit fresh).1
    exact ⟨Band.folded fresh plan stem h z v,
      Band.plain fresh plan stem v after p (v:=v.family) rfl f h g,
      Band.forward fresh plan stem h⟩
  | scrub direct _ =>
    obtain ⟨d,key,_⟩ := scrubMark route
    exact ⟨z.scrub _ _,p.scrub h key _,fun m=>m⟩
  | swing turn _ _ =>
    have key := Desk.swingRead route
    exact ⟨z.swing h key _,p.swing h key turn,fun old=>
      False.elim (by have := old _ _ key;have := turn.sends;grind)⟩

namespace Station
variable (h : Station sc u s w)
include h

theorem fuseAt (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fresh : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    Station sc u z (w.fuse s i j t b) ∧
      (Forward s.desk s.mark→Forward z.desk z.mark) := by
  have r := h.armed.ready
  have f := r.live.forkRead hit same
  obtain ⟨port,plain,fw⟩ := applied h.escrow.toNetwork h.ports h.plain r.table r.live hit f fresh rfl
    (r.live.routed r.active hit f)
  exact ⟨⟨h.armed.fuseAt hit same fresh,h.escrow.fuseAt h.armed hit same fresh,
    h.shield.fuseAt h.armed hit same fresh,port,plain⟩,fw⟩

theorem rose (no : s.desk.meet=none) (yes : s.desk.discover=some (i,j)) :
    Station sc u (s.rising i j) w ∧
      (Forward s.desk s.mark→Forward (s.rising i j).desk (s.rising i j).mark) := by
  have r := h.armed.ready
  obtain ⟨_,_,idle,_,hit⟩ := r.live.discovered yes
  have mi := (ForestLine.Executable.Shelf.places r.live.sparse hit).2
  have g := h.escrow.toNetwork
  exact ⟨⟨(h.armed.rose no yes).1,h.escrow.woke idle mi r.rest h.armed.quiet i,
    h.shield.wake r.live mi idle i,h.ports.woke g r.rest mi idle i,
    h.plain.woke g r.table r.rest mi idle r.live i⟩,
    fun f=>f.woke g r.rest h.armed.quiet mi idle i⟩

theorem next (e : s.next=some z) :
    Station sc u z (w.next s) ∧ (Forward s.desk s.mark→Forward z.desk z.mark) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      exact h.rose m q
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact h.fuseAt m same (s.desk.fresh _)
    simp [same] at e

theorem loop (n : Nat) :
    let z := (Frontline.loop n s).last
    Station sc u z (Books.loop n s w) ∧ (Forward s.desk s.mark→Forward z.desk z.mark) := by
  induction n generalizing s w with
  | zero => exact ⟨h,fun x=>x⟩
  | succ n ih =>
    rw [Frontline.loop,Books.loop]
    cases e : s.next with
    | none => exact ⟨h,fun x=>x⟩
    | some z =>
      have m := h.next e
      exact ⟨(ih m.1).1,fun f=>(ih m.1).2 (m.2 f)⟩

theorem run : Station sc u s.run.last (w.run s) ∧
    (Forward s.desk s.mark→Forward s.run.last.desk s.run.last.mark) := h.loop _

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem valid : Feasible sc u s.desk.shelf.B s.desk.shelf.N s.desk.shelf.D s.desk.shelf.E
    s.desk.shelf.M s.desk.shelf.K w.sets w.q w.cs w.p :=
  h.escrow.valid h.armed.ready.table

#print axioms fuseAt
#print axioms run
#print axioms valid
end Station
end Exit
end PortChart
