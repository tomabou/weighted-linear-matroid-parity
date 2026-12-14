import PortRecordSetup

/-! Destructive tree extraction enumerates *exactly once* the selected
endpoint pointers. Duplicate prices are allowed: uniqueness follows
from physical pointer addresses, not tie-breaking conventions. -/
namespace PortRecordArena
open Lean.Grind ParityCode PortDeadlineTree
open PortDeadlineOrder (Stream)
open PortRecordRoute (ord traceAt)
open PortDeadlineMerge (key)
open ParityPrice (Lex)

theorem uniqueStream {Q : Type} [LE Q] [DecidableLE Q] [Std.IsLinearOrder Q]
    {d : Nat} {t : Tree Q d} {vs : List (Entry Q)} (k : Entry Q → Nat)
    (e : Stream t vs)
    (inj : ∀ p q a b, t.at p=some a → t.at q=some b → k a=k b → p=q) :
    (vs.map k).Nodup := by
  induction e with
  | stop => exact .nil
  | @take tr a rest p _ live tail ih =>
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro dup
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp dup
      obtain ⟨q,hq⟩ := (tail.mem_iff b).mp hb
      rw [Tree.set_at] at hq
      split at hq
      · contradiction
      · exact absurd (inj p q a b live hq eq.symm) (by assumption)
    apply ih
    intro q r b c hq hr eq
    rw [Tree.set_at] at hq hr
    split at hq
    · contradiction
    split at hr
    · contradiction
    exact inj q r b c hq hr eq

#print axioms uniqueStream

namespace Zone
variable {F P : Type} {g : Zone} {x : Ctrl F P} {xs : List Nat}
  {vs : List (Entry (Lex P))} [LE P] [DecidableLE P]

def tag (x : Ctrl F P) (v : Entry (Lex P)) := x.index (v.2+2)

theorem Progress.selected (p : g.Progress x xs g.size)
    {w : Route g.depth} {a : Entry (Lex P)}
    (h : (g.heap.state x).at w=some a) :
    ord w∈xs ∧ tag x a=g.ptr (ord w) ∧ a.1=key x (tag x a) := by
  rw [p.atLeaf w] at h
  split at h
  · cases h
    obtain ⟨_,_,l,r⟩ := p.toResident.record w
    refine ⟨by assumption,l,?_⟩
    change key x (g.id (ord w))=key x (x.index (g.id (ord w)+2))
    rw [l,r]
  contradiction

variable [Std.IsLinearOrder P]

theorem Progress.permutation (p : g.Progress x xs g.size)
    (ordxs : xs.Pairwise (· < ·)) (bounded : ∀ i∈xs, i<g.size)
    (e : Stream (g.heap.state x) vs) :
    (vs.map (tag x)).Perm (xs.map g.ptr) := by
  apply ParityInitBest.rearrange
  · apply uniqueStream _ e
    intro w v a b ha hb eq
    rw [(p.selected ha).2.1,(p.selected hb).2.1] at eq
    apply PortRecordRoute.inj
    unfold ptr PortRecordStride.endpoint at eq
    omega
  · apply List.pairwise_map.mpr
    exact ordxs.imp (by intro i j lt;unfold ptr PortRecordStride.endpoint;omega)
  intro k
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨w,hw⟩ := (e.mem_iff a).mp m
    exact ⟨ord w,(p.selected hw).1,(p.selected hw).2.1.symm⟩
  rintro ⟨i,m,rfl⟩
  let w := traceAt g.depth i
  have iw : ord w=i := PortRecordRoute.index (bounded i m)
  have h := p.atLeaf w
  rw [iw,ite_eq_left m] at h
  exact ⟨_,(e.mem_iff _).mpr ⟨w,h⟩,(p.selected h).2.1.trans (congrArg g.ptr iw)⟩

theorem Progress.inOrder (p : g.Progress x xs g.size)
    (e : Stream (g.heap.state x) vs)
    (l : vs.Pairwise (fun a b => a.1≤b.1)) :
    (vs.map (tag x)).Pairwise (fun a b => key x a ≤ key x b) := by
  apply List.pairwise_map.mpr
  refine l.imp_of_mem ?_
  intro a b ma mb le
  obtain ⟨_,ha⟩ := (e.mem_iff a).mp ma
  obtain ⟨_,hb⟩ := (e.mem_iff b).mp mb
  rw [←(p.selected ha).2.2,←(p.selected hb).2.2]
  exact le

#print axioms Progress.selected
#print axioms Progress.permutation
#print axioms Progress.inOrder

end Zone
end PortRecordArena
