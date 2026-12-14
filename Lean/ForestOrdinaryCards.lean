import ForestDirectory
import ForestOneline

namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityPriceRead ParityExplore
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {x i j : Nat}

theorem outerIndex (m : i ∈ ids u) (on : k.directory.At i x) : x/2 = i := by
  have ch := k.col.chronicle
  have sx := (k.landed.send x).mp on.1
  have e : (select u k.raw.z).blockAt u x = i := on.2
  by_cases inc : k.q.lines (x/2)
  · rw [Post.insideBlock k.read inc] at e
    exact False.elim (Post.realId m e.symm)
  rw [Post.outsideBlock k.read (ch.market.pattern.axes _ sx).1 inc] at e
  exact e

theorem outerLine (on : k.directory.At (x/2) x) (out : ¬ k.q.lines (x/2)) :
    k.directory.Single k.raw.t.B (x/2) := by
  have ch := k.col.chronicle
  have sx := (k.landed.send x).mp on.1
  have m := (ch.market.pattern.axes _ sx).1
  have no : (select u k.raw.z).uses (x/2) ≠ true :=
    fun e => out ((Post.usesEq k.read _).mp e)
  refine ⟨m,ite_eq_right no,rfl,?_,fun _ => k.outerIndex m,?_⟩
  · have e := ch.rooted k.read k.ranked sx out
    rw [Post.outsideBlock k.read m out] at e
    exact e
  intro ns i j u v
  have a := k.outerIndex m u
  have b := k.outerIndex m v
  have si := (k.landed.send i).mp u.1
  have sj := (k.landed.send j).mp v.1
  have e := ch.market.pattern.pair (ch.market.pattern.axes i si).1
    (by rw [a]; exact out) (by rw [a]; exact ns) (ch.market.pattern.axes i si).2
  exact Classical.byContradiction (fun n => (e.mp si) ((show j = mate i by
    have := partner i; omega) ▸ sj))

theorem outerPrice (on : k.directory.At (x/2) x) (out : ¬ k.q.lines (x/2)) :
    Enc sc (k.directory.g.h x - k.directory.input (k.directory.prev (x/2)))
      (ParityRoute.code (ForestPlain.piece k.raw.t.B x) k.directory.ls) := by
  have ch := k.col.chronicle
  have sx := (k.landed.send x).mp on.1
  have m := (ch.market.pattern.axes _ sx).1
  cases e : source k.raw.t.B (x/2) with
  | true =>
    rw [(k.outerLine on out).root.mpr e,Book.input]
    have root := Post.shiftedPrice (ForestPlain.rootEnc k.cert.pending.2.2.2.form x m e)
    have old := ch.retained (x:=x) (.inr ((plus u k.raw.t.B k.raw.z.h
      k.raw.z.forest x).mpr ⟨m,.inl e⟩))
    change Enc sc (k.raw.b.state.h x - -(k.raw.b.state.time + k.raw.z.time)) _
    rw [show k.raw.b.state.h x - -(k.raw.b.state.time + k.raw.z.time) =
      k.raw.z.h x + k.raw.z.time by grind]
    exact root
  | false =>
    obtain ⟨y,p,a⟩ := ch.ordinary k.ranked x sx out e
    have pr : k.directory.prev (x/2) = some y := p
    rw [pr,Book.input]
    have fee := (linePrice k.cert.pending.2.2.2 (x:=x) (g:=mate x)
      (mem:=m) (ne:=(partner x).2.symm) (partner x).1 e).1 _ rfl
    have sum := ch.ordinaryTotal m out e
    have zero := a.zero
    change Enc sc (k.raw.b.state.h x - k.raw.b.state.h y) _
    rw [show k.raw.b.state.h x - k.raw.b.state.h y =
      k.raw.z.h x + k.raw.z.h (mate x) by grind,ForestPlain.piece,ite_eq_right (by rw [e]; decide)]
    exact fee

theorem outerCard (on : k.directory.At (x/2) x) (out : ¬k.q.lines (x/2)) :
    k.directory.Card sc (x/2) := by
  have localLine := k.outerLine on out
  apply localLine.card k.eligible on
  intro y my
  have e := localLine.actual y my
  rw [←e] at my out ⊢
  exact k.outerPrice my out

#print axioms outerIndex
#print axioms outerLine
#print axioms outerPrice
#print axioms outerCard

end ForestLine.Executive.Packet
