import ForestDoubles
import ForestNoRescan
import ForestChart

/-!
An integer observer for the dynamic dual chart. Only transported
sender prices need exact encoding in the original auxiliary unit.
A dial may have arbitrary duration: no integrality assumption on
elapsed time or the physical nonsender prices is added.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport ForestLine.Executable ParityPriceRead ParityRoute
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g a b : Nat}

  {c : Choice} {s : Pulse P}


noncomputable def value (sc : Scalars P) (z : Result P) (s : Pulse P) (p : Lex P) : Int :=
  ParityPriceRead.read sc (p + (s.time + z.time))

noncomputable def shift (sc : Scalars P) (z : Result P) (s : Pulse P) : Int :=
  ParityPriceRead.read sc ((s.time + z.time) + (s.time + z.time))

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  [Std.IsLinearOrder P] [OrderedAdd P] in
theorem shiftedPrice {h p : Lex P} {n : Int}
    (pay : Enc sc (h - ⟨0,-p.aux⟩) n) : Enc sc (h + p) n := by
  change (h.aux - -p.aux) + (h.aux - -p.aux) = _ at pay
  change h.aux + p.aux + (h.aux + p.aux) = _
  grind

namespace Chronicle
variable (ch : q.Chronicle c s)
include ch

theorem senderEnc (hx : x ∈ s.R) :
    ∃ n, Enc sc (s.h x + (s.time + z.time)) n := by
  obtain ⟨m⟩ := ch.anchored
  obtain ⟨i,rfl⟩ := m.visible _ hx
  rw [←AddCommMonoid.add_assoc]
  exact ⟨_,shiftedPrice (m.tree.encode m.prices i)⟩

theorem shiftEq (hx : x ∈ s.R) (hy : y ∈ s.R) (tight : s.h x + s.h y = 0) :
    value sc z s (s.h x) + value sc z s (s.h y) = shift sc z s := by
  obtain ⟨_,a⟩ := ch.senderEnc hx
  obtain ⟨_,b⟩ := ch.senderEnc hy
  exact ParityPriceRead.shift sc a b tight

theorem localPrice {n : Int} (hy : y ∈ s.R) (e : Enc sc (s.h x - s.h y) n) :
    value sc z s (s.h x) = n + value sc z s (s.h y) := by
  obtain ⟨_,b⟩ := ch.senderEnc hy
  have a := ParityPriceRead.add sc e b
  rw [show s.h x - s.h y + (s.h y + (s.time + z.time)) =
      s.h x + (s.time + z.time) by grind] at a
  rw [value,value,decode sc a,decode sc b]

theorem retained (first : q.initial x) : s.h x + s.time = z.h x := by
  induction ch with
  | seed v h =>
    rw [startEq h]
    change q.reduced x + 0 = _
    rw [q.oldHeight (active (Reach.start (q:=q)) _ first).1,AddCommMonoid.add_zero]
  | @dial s δ prev _ ih =>
    have plus : q.duty (send s) s.L x = .plus :=
      q.plusAt.mpr (.inl (prev.market.pattern.keep _ first))
    change ParityGuard.move _ (s.h x) δ + (s.time + δ) = _
    rw [plus,ParityGuard.move]
    grind
  | attach _ _ _ ih => exact ih

theorem rootPrice {n : Int} (first : q.initial x)
    (e : Enc sc (z.h x - ⟨0,-z.time.aux⟩) n) :
    value sc z s (s.h x) = n := by
  rw [value,←AddCommMonoid.add_assoc,ch.retained first]
  exact decode sc (shiftedPrice e)

theorem localOld {n : Int} (first : q.initial x) (parent : q.initial y)
    (e : Enc sc (z.h x - z.h y) n) :
    value sc z s (s.h x) = n + value sc z s (s.h y) := by
  apply ch.localPrice (ch.market.pattern.keep _ parent)
  rw [show s.h x - s.h y = z.h x - z.h y by
    rw [←ch.retained first,←ch.retained parent]; grind]
  exact e

theorem liveAt (hx : x ∈ s.R) (inside : q.lines (x/2)) : q.node.live x := by
  induction ch with
  | seed v h =>
    rw [startEq h] at hx
    have visit := (q.finish v).1
    change x ∈ q.result.1 at hx
    generalize e : q.result.1 = R at hx visit
    generalize e' : q.result.2 = L at visit
    clear e e'
    suffices ∀ (S : Nat → Prop) (L : List Nat), q.Reach S L → S x → q.node.live x from
      this _ _ visit hx
    intro S L run
    induction run with
    | start =>
      rintro (l|l)
      · exact l
      exact q.edit.retains ⟨x,l⟩ inside
    | @add S L a g prev _ hg _ ih =>
      rintro (l|rfl)
      · exact ih l
      rw [(partner g).1] at inside
      exact ((passive prev _ hg).2 inside).elim
  | dial _ _ ih => exact ih hx
  | @attach s a g prev _ hg ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · rw [(partner g).1] at inside
      exact ((prev.market.pattern.idle _ hg).2 inside).elim
    exact ih h

theorem groupedSender (hx : x ∈ s.R) : q.grouped x ↔ q.node.live x := by
  refine ⟨fun h => ch.liveAt hx (h.resolve_right ?_),fun h => .inl ((q.exactLive _).mp h).1⟩
  intro h
  have f := fresh (ch.market.pattern.axes _ hx).1
  exact h.2.elim f.1 f.2

theorem ordinaryTotal (mem : x/2 ∈ ids u) (ex : ¬q.lines (x/2))
    (ns : source t.B (x/2) = false) :
    s.h x + s.h (mate x) = z.h x + z.h (mate x) := by
  have same := (partner x).1
  have mem' : mate x/2 ∈ ids u := same.symm ▸ mem
  have ex' : ¬q.lines (mate x/2) := same.symm ▸ ex
  induction ch with
  | seed v h =>
    rw [startEq h]
    change q.reduced x + q.reduced (mate x) = _
    rw [q.oldHeight mem,q.oldHeight mem']
  | @dial s δ prev _ ih =>
    have p := prev.market.pattern
    have role : q.positive (send s) x ↔ send s x :=
      ⟨fun e => e.resolve_right (fun b => ex ((q.interiorReal mem).mp b)),Or.inl⟩
    have role' : q.positive (send s) (mate x) ↔ send s (mate x) :=
      ⟨fun e => e.resolve_right (fun b => ex' ((q.interiorReal mem').mp b)),Or.inl⟩
    change ParityGuard.move (q.duty (send s) s.L x) (s.h x) δ +
      ParityGuard.move (q.duty (send s) s.L (mate x)) (s.h (mate x)) δ = _
    rw [duty,duty,role,role',same]
    by_cases idle : x/2 ∈ s.L
    · have no : ¬ send s x := fun l => (p.axes _ l).2 idle
      have no' : ¬ send s (mate x) := fun l => (p.axes _ l).2 (same.symm ▸ idle)
      rw [ite_eq_right no,ite_eq_right no',ite_eq_left idle,ParityGuard.move,ParityGuard.move,ih]
    rw [ite_eq_right idle,p.pair mem ex ns idle]
    by_cases member : send s (mate x)
    · rw [ite_eq_left member,ite_eq_right (fun n => n member),ParityGuard.move,ParityGuard.move]
      grind
    rw [ite_eq_left member,ite_eq_right member,ParityGuard.move,ParityGuard.move]
    grind
  | attach _ _ _ ih => exact ih

theorem ordinaryPrice (ex : ¬q.lines (x/2)) (ns : source t.B (x/2) = false)
    (anc : q.Anchor s y (mate x)) :
    value sc z s (s.h x) =
      code (digit (x/2) (coeff t.B (x/2))) (ids u) + value sc z s (s.h y) := by
  have mx := anc.child
  rw [inverseMate] at mx
  have mem := (ch.market.pattern.axes _ mx).1
  have fee := (linePrice w (x:=x) (g:=mate x) (mem:=mem) (ne:=(partner x).2.symm)
    (partner x).1 ns).1 _ rfl
  apply ch.localPrice anc.parent
  rw [show s.h x - s.h y = z.h x + z.h (mate x) by
    have := ch.ordinaryTotal mem ex ns; have := anc.zero; grind]
  exact fee

#print axioms shiftedPrice
#print axioms senderEnc
#print axioms shiftEq
#print axioms localPrice
#print axioms retained
#print axioms rootPrice
#print axioms localOld
#print axioms liveAt
#print axioms groupedSender
#print axioms ordinaryTotal
#print axioms ordinaryPrice
end Chronicle
end ForestLine.Post
