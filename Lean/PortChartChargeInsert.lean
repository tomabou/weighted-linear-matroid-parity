import PortChartDeskExit

/-! Adding both sides of a zero-total border cannot change a paid odd cut if its two new endpoints have the same old membership. The signed weights of all old lines are retained, in either orientation. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ParityPivotDual (col)
open ParityOptimal (price_append pop_append)
open ForestLine.Executable (Clip)
variable {J : Type} {B N D E : List Nat}
    {S : J → Nat → Bool} {cs : List J} {q : J → Lex P} {p p' : Nat → Lex P} {t : Nat}
    {s : ForestLine.Executable.Shelf F} {e : Clip}

omit [Field F] [DecidableEq F] in
theorem Charges.reprice (h : Charges sc u B N D E S q cs p)
    (part : (ends (graph u)).Perm (B++N))
    (fixed : ∀ i∈(B++D)++(N++E), p' i=p i) :
    Charges sc u B N D E S q cs p' := by
  have agree : ∀ i∈(B++N)++(D++E), p' i=p i :=
    fun i hi => fixed _ ((grouping B N D E).mem_iff.mpr hi)
  refine ⟨?_,h.same,h.odd,?_⟩
  · intro f hf
    have m := bothEnds hf
    rw [←h.pairs _ hf]
    unfold col
    rw [agree _ (List.mem_append_left _ (part.mem_iff.mp m.1)),
      agree _ (List.mem_append_left _ (part.mem_iff.mp m.2))]
  · have eq : (D++E).map p'=(D++E).map p :=
      List.map_congr_left fun i hi=>agree i (List.mem_append_right _ hi)
    rw [←h.total,price,eq];rfl

omit [Field F] [DecidableEq F] in
theorem Charges.attach (h : Charges sc u B N D E S q cs p)
    (part : (ends (graph u)).Perm (B++N)) (fresh : t∉(B++D)++(N++E))
    (cancel : p t+p b=0) (both : ∀ j∈cs,0<q j→S j t=S j b) :
    Charges sc u B N (t::D) (b::E) S q cs p := by
  have unchanged (i : Nat) (hi : i∈ends (graph u)) : col (B++t::D) p i=col (B++D) p i := by
    have old := part.mem_iff.mp hi
    have ne : i ≠ t := by
      intro he; subst i
      exact fresh ((grouping B N D E).mem_iff.mpr (List.mem_append_left _ old))
    simp [col,ne]
  refine ⟨?_,h.same,?_,?_⟩
  · intro f hf
    have m := bothEnds hf
    rw [unchanged _ m.1,unchanged _ m.2,h.pairs _ hf]
  · intro j hj pos
    have parity := h.odd _ hj pos
    simp only [pop_append,pop,both _ hj pos] at parity ⊢
    omega
  · rw [←h.total,price_append,price_append]
    change (p t + price p D) + (p b + price p E) = _
    grind

omit [DecidableEq F] in
theorem Charges.extend (h : Charges sc u s.B s.N s.D s.E S q cs p)
    (part : (ends (graph u)).Perm (s.B++s.N))
    (fresh : s.Fresh e) (fixed : ∀ i∈s.axes,p' i=p i)
    (add : ∀ r, e.stem=some r →
      p' e.tip+p' e.bud=0 ∧ ∀ j∈cs,0<q j→S j e.tip=S j e.bud) :
    let z := s.applyClip e
    Charges sc u z.B z.N z.D z.E S q cs p' := by
  have old := h.reprice part fixed
  dsimp only [ForestLine.Executable.Shelf.applyClip]
  cases he : e.stem with
  | none => exact old
  | some r =>
    have ⟨cancel,same⟩ := add r he
    dsimp only
    split
    · exact old.attach part fresh.1 cancel same
    · exact old.attach part fresh.2.1 ((AddCommMonoid.add_comm _ _).trans cancel)
        (fun j m pos => (same j m pos).symm)

#print axioms Charges.extend
end Exit
end PortChart
