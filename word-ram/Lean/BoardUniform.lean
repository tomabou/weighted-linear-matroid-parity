import BoardAvailable
import BoardPairSelected
/-!
The epoch bit is *constant on an entire current block*, not only on its
listed senders. Thus an idle or reverse bud supplies real prices for
every still hidden internal coordinate that can later reappear.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildLive RebuildBorderShape RebuildRetire RebuildBorder
open RebuildMove (bud tip)
variable {F P : Type} {s : Log F P} {a : Desk F P} {f : Frontline F P}
  {i j d t r x y k g e p : Nat} {c : Cutout} {u : Roster}
  {mark : Nat → Option Nat} {pool : Nat → Roster}

def Uniform (s : Log F P) :=
  ∀ i ∈ s.desk.shelf.axes, ∀ j ∈ s.desk.shelf.axes,
    s.desk.s.g.block i = s.desk.s.g.block j → s.finalStage i = s.finalStage j

namespace Uniform
theorem initial (a : Desk F P) : (init a).Uniform := fun _ _ _ _ _ => rfl

variable (h : s.Uniform)
include h
theorem atBit (mi : i ∈ s.desk.shelf.axes) (bit : s.finalStage i = false) :
    s.Dark (s.desk.s.g.block i) :=
  fun j mj eq => (h j mj i mi eq).trans bit

theorem idle (cov : s.Covered) (mi : i ∈ s.desk.shelf.axes)
    (off : s.desk.s.g.role i = .idle) : s.Dark (s.desk.s.g.block i) :=
  h.atBit mi (cov i mi off)

theorem active (rev : s.Reversible mark) (mi : i ∈ s.desk.shelf.axes)
    (plus : s.desk.s.g.role i = .plus) (label : mark (s.desk.s.g.block i) = some i) :
    s.Dark (s.desk.s.g.block i) :=
  h.atBit mi (rev _ plus label)

theorem wake : (s.wake u x y).Uniform := by
  intro i mi j mj eq
  change s.desk.s.g.block i = s.desk.s.g.block j at eq
  simp [Log.wake,enter,h i mi j mj eq,eq]

theorem paste {M K : Nat → Nat → F} : (s.paste M K).Uniform := by
  intro i mi j mj eq
  simp [Log.paste,enter,h i mi j mj eq]

variable [Field F]
theorem swing : (s.swing d r).Uniform := by
  intro i mi j mj eq
  change s.desk.s.g.block i = s.desk.s.g.block j at eq
  simp [Log.swing,enter,h i mi j mj eq,eq]

theorem scrub : (s.scrub d r).Uniform := h

variable [IntModule P] [LE P] {sc : Scalars P} {δ : Lex P}
  {b : RebuildLive.State F (Lex P)} {m : k ∈ b.w.keys}
omit [Field F] [LE P] in
theorem tick : (s.tick δ).Uniform := h

omit [LE P] [IntModule P] in
theorem split (ds : Charted s b)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N))
    {key owner : Nat → Nat}
    (sub : ∀ i ∈ b.w.panel, ∀ j ∈ b.w.panel,
      (s.expand b k m key owner).desk.s.g.block i = (s.expand b k m key owner).desk.s.g.block j →
      s.desk.s.g.block i = s.desk.s.g.block j) :
    (s.expand b k m key owner).Uniform := by
  have perm : (s.expand b k m key owner).desk.shelf.axes.Perm (retired b k m).w.panel :=
    RebuildRep.concat (s:=retired b k m) part
  intro i mi j mj eq
  have l := insidePanel (RebuildRetire.ext m) (perm.mem_iff.mp mi)
  have r := insidePanel (RebuildRetire.ext m) (perm.mem_iff.mp mj)
  simp [Log.expand,enter,h i (ds.axes.mem_iff.mpr l) j (ds.axes.mem_iff.mpr r) (sub i l j r eq)]

theorem fold (plan : s.desk.s.Plan c t d)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d)) :
    (s.fold c t d).Uniform := by
  let z := s.fold c t d
  have place : ∀ i ∈ z.desk.shelf.axes,
      (z.desk.s.g.block i = s.desk.s.tipKey c ∧ z.finalStage i = true) ∨
      (z.desk.s.g.block i ≠ s.desk.s.tipKey c ∧ z.desk.s.g.block i = s.desk.s.g.block i ∧
       i ∈ s.desk.shelf.axes ∧ z.finalStage i = s.finalStage i) := by
    intro i mi
    rcases (Shelf.axisRead (s:=s.desk.shelf) (d:=s.desk.tag c t d)).mp mi with old|new
    · have key : z.desk.s.g.block i = c.fuse s.desk.s.g.block i := (Book.oldAxis fresh old).2
      obtain ⟨nt,nd⟩ : i ≠ t ∧ i ≠ d := Shelf.freed fresh old
      by_cases on : s.desk.s.activeKey c (s.desk.s.g.block i)
      · exact .inl ⟨key.trans ((plan.keyTest _).mpr on),by simp [z,Log.fold,enter,on]⟩
      have eq := key.trans (ite_eq_right on)
      exact .inr ⟨fun e => plan.away on (eq.symm.trans e),eq,old,by
        simp [z,Log.fold,enter,on,nt,nd]⟩
    rcases new.2 with eq|eq
    · change i = t at eq; subst i
      exact .inl ⟨(Book.stemKey _ _ _ _).1,by simp [z,Log.fold,enter]⟩
    change i = d at eq; subst i
    exact .inl ⟨(Book.stemKey _ _ _ _).2,by simp [z,Log.fold,enter]⟩
  intro i mi j mj eq
  change z.desk.s.g.block i = z.desk.s.g.block j at eq
  rcases place i mi with ⟨li,bi⟩|⟨ni,li,oi,bi⟩ <;>
    rcases place j mj with ⟨lj,bj⟩|⟨nj,lj,oj,bj⟩
  · exact bi.trans bj.symm
  · exact False.elim (nj (eq.symm.trans li))
  · exact False.elim (ni (eq.trans lj))
  exact bi.trans ((h i oi j oj (li.symm.trans (eq.trans lj))).trans bj.symm)

omit [LE P] in
theorem patch (ds : Charted (s.tick δ) b)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)) :
    (s.patch b k m e p r δ).Uniform := by
  let z := s.tick δ
  have h0 : (z.expand b k m z.desk.s.g.block z.desk.s.owner).Uniform := by
    apply h.tick.split ds part
    intro i _ j _ eq
    simpa only [z,expand,enter,ite_self] using eq
  have hw := h0.wake (u:=⟨e,[p]⟩) (x:=r) (y:=e)
  intro i mi j mj eq
  have step := hw i mi j mj
  apply step
  change (s.tick δ).desk.s.g.block i = (s.tick δ).desk.s.g.block j at eq
  simpa only [z,Log.wake,enter,Desk.wake,Book.wake,expand,ite_self] using eq

#print axioms initial
#print axioms active
#print axioms split
#print axioms fold
#print axioms patch
end Uniform
end BoardCalendar.Log
