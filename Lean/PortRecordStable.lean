import PortRecordBank

/-! Equal-key labels keep their original numerical order. The proof
uses the actual left-biased merge command and the binary leaf layout;
price distinctness is not assumed. -/
namespace PortRecordStable
open Lean.Grind PortDeadlineTree PortRecordRoute PortDeadlineOrder
open ParityCode
open ParityPrice (Lex)
open PortDeadlineMerge (key)
open PortRecordArena (Zone)
open PortRecordArena.Zone (tag)

variable {Q : Type} [LE Q] [DecidableLE Q] {d : Nat}

theorem bias {l r : Option (Entry Q)} {a : Entry Q} (best : choose l r=some a) :
    l=some a ∨ (r=some a ∧ ∀ b, l=some b → ¬b.1≤a.1) := by
  cases l with
  | none =>
    rw [choose] at best
    exact .inr ⟨best,by intro b h;contradiction⟩
  | some x =>
    cases r with
    | none => exact .inl best
    | some y =>
      rw [choose] at best
      split at best
      · exact .inl best
      rename_i no
      exact .inr ⟨best,by intro b h;cases h;cases best; exact no⟩

variable [Std.IsLinearOrder Q]

theorem winner (t : Tree Q d) (ok : t.Valid) {a : Entry Q} (e : t.best=some a) :
    ∃ p, t.at p=some a ∧ ∀ q b, t.at q=some b → b.1≤a.1 → ord p≤ord q := by
  induction t with
  | leaf v =>
    exact ⟨.here,e,by intro q _ _ _;cases q;exact Nat.le_refl _⟩
  | fork v l r il ir =>
    obtain ⟨eq,hl,hr⟩ := ok
    change v=some a at e
    rcases bias (eq.symm.trans e) with left|⟨right,no⟩
    · obtain ⟨p,h,low⟩ := il hl left
      refine ⟨.left p,h,?_⟩
      intro q b hit le
      cases q with
      | left q => exact low q b hit le
      | right q =>
        have sm := small p
        rw [ord,ord];omega
    obtain ⟨p,h,low⟩ := ir hr right
    refine ⟨.right p,h,?_⟩
    intro q b hit le
    cases q with
    | left q =>
      obtain ⟨u,best,win⟩ := l.best_good hl q hit
      exact False.elim (no u best (Std.le_trans win le))
    | right q =>
      rw [ord,ord];exact Nat.add_le_add_left (low q b hit le) _

theorem inOrder {t : Tree Q d} {xs : List (Entry Q)} (s : Stream t xs)
    (ok : t.Valid) (rank : Entry Q → Nat)
    (sorted : ∀ p q a b, t.at p=some a → t.at q=some b → ord p≤ord q → rank a≤rank b) :
    xs.Pairwise (fun a b => b.1≤a.1 → rank a≤rank b) := by
  induction s with
  | stop => exact .nil
  | @take t a rest p e _ tail ih =>
    obtain ⟨q,h,first⟩ := winner t ok e
    refine List.pairwise_cons.mpr ⟨?_,ih (t.set_valid p none ok) ?_⟩
    · intro b m le
      obtain ⟨v,vh⟩ := (tail.mem_iff b).mp m
      rw [Tree.set_at] at vh
      split at vh
      · contradiction
      exact sorted q v a b h vh (first v b vh le)
    intro u v b c bu cv le
    rw [Tree.set_at] at bu cv
    split at bu
    · contradiction
    split at cv
    · contradiction
    exact sorted u v b c bu cv le

def Ties {F P : Type} [LE P] (x : Ctrl F P) (ys : List Nat) :=
  ys.Pairwise (fun a b => key x b≤key x a → a≤b)

theorem ties {F P : Type} [LE P] [DecidableLE P] [Std.IsLinearOrder P]
    {x : Ctrl F P} {g : Zone} {xs : List Nat} {vs : List (Entry (Lex P))}
    (p : g.Progress x xs g.size) (e : Stream (g.heap.state x) vs) :
    Ties x (vs.map (tag x)) := by
  have sorted := inOrder e p.tree (tag x) (by
    intro u v a b ha hb le
    rw [(p.selected ha).2.1,(p.selected hb).2.1]
    unfold Zone.ptr PortRecordStride.endpoint
    omega)
  apply List.pairwise_map.mpr
  refine sorted.imp_of_mem ?_
  intro a b ma mb le
  obtain ⟨_,ha⟩ := (e.mem_iff a).mp ma
  obtain ⟨_,hb⟩ := (e.mem_iff b).mp mb
  rw [←(p.selected ha).2.2,←(p.selected hb).2.2]
  exact le

#print axioms bias
#print axioms winner
#print axioms inOrder
#print axioms ties

end PortRecordStable
