import WordPriceAxis
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d l B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}


/-- Semantic moving class of the raw ledger. The peculiar hidden MINUS case
is not discarded: its raw price is stationary when it is not an owner. -/
def grade (a : Desk F P) (mark : Nat → Option Nat) (i : Nat) : Role :=
  match mark (a.s.g.block i) with
  | none => a.s.g.role i
  | some d => if i=d then a.s.g.role d else .idle

def Interior (π : Axis (Lex P)) (S : Nat) (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) :=
  ∀ i∈a.shelf.axes, ∀ d, mark (a.s.g.block i)=some d → i ≠ d → π.Small S (w.p i)

def Stationary (π : Axis (Lex P)) (M : Nat) (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) :=
  ∀ i∈a.shelf.axes, grade a mark i=.idle → π.Small M (w.p i)

def Senders (π : Axis (Lex P)) (S : Nat) (a : Desk F P) :=
  ∀ i, a.s.g.role i=.plus → π.Whole S (a.s.g.h i - a.s.origin)

theorem uncovered (notin : ∀ k∈w.cs,w.sets k i=false) :
    height w.sets w.cs w.p w.q i=w.p i := by
  have zero : depth w.sets w.q w.cs i=0 := by
    generalize w.cs = ys at *
    induction ys with
    | nil => rfl
    | cons k ys ih =>
      rw [depth,notin _ List.mem_cons_self,ih (fun j hm => notin j (List.mem_cons_of_mem _ hm))]
      simp;grind
  rw [height,zero];grind

theorem exceptOne {zs : List Nat} (distinct : zs.Nodup)
    (normal : ∀ k∈zs, k ≠ l → w.sets k i=true → π.Small S (w.q k))
    (special : π.Small B (w.q l)) :
    π.Small (B + zs.length*S) (depth w.sets w.q zs i) := by
  have ordinary (t : List Nat) (h : ∀ k∈t, w.sets k i=true → π.Small S (w.q k)) :
      π.Small (t.length*S) (depth w.sets w.q t i) := by
    induction t with
    | nil => exact π.empty _
    | cons k t ih =>
      rw [depth,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply Axis.Small.add _ (ih fun l m => h _ (List.mem_cons_of_mem _ m))
      split
      · exact h _ List.mem_cons_self (by assumption)
      exact π.empty _
  induction zs with
  | nil => exact π.empty _
  | cons k zs ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp distinct
    have rest := fun j m => normal j (List.mem_cons_of_mem _ m)
    rw [depth,List.length_cons,Nat.succ_mul]
    by_cases eq : k=l
    · subst k
      have short := ordinary zs fun j m => rest j m (fun e => off (e ▸ m))
      have part : π.Small B (if w.sets l i then w.q l else 0) := by
        split
        · exact special
        exact π.empty _
      exact (part.add short).mono (by omega)
    have part : π.Small S (if w.sets k i then w.q k else 0) := by
      split
      · exact normal _ List.mem_cons_self eq (by assumption)
      exact π.empty _
    exact (part.add (ih tail rest)).mono (by omega)

def margin (n S : Nat) := (S+S)+n*(S+S)

theorem idle (h : Station sc u s w)
    (small : Interior π S s.desk s.mark w) (stable : Stationary π M s.desk s.mark w)
    (m : i∈s.desk.shelf.axes) (idle : s.desk.s.g.role i=.idle) :
    π.Small (M+margin w.cs.length S) (s.desk.s.g.h i) := by
  have z := h.ports
  have v := h.escrow.toNetwork
  rw [h.escrow.passive i m idle]
  cases key : s.mark (s.desk.s.g.block i) with
  | none =>
    rw [uncovered (w:=w) (i:=i) (fun _ m => z.unmarked v key m)]
    exact (stable i m (by simp [grade,key,idle])).mono (Nat.le_add_right ..)
  | some d =>
    obtain ⟨md,bd,no⟩ := v.marks _ _ key
    have role : s.desk.s.g.role d=.idle := by
      by_cases eq : i=d
      · rwa [←eq]
      have rev := z.sweep _ _ key _ m rfl eq (.inr idle)
      rw [idle] at rev
      cases e : s.desk.s.g.role d <;> simp [e,reverseRole] at rev ⊢
    have marked := stable _ md (by simp [grade,bd,key,role])
    by_cases same : i=d
    · subst i; rw [uncovered no]; exact marked.mono (Nat.le_add_right ..)
    obtain ⟨l,ml,edge,scope⟩ := z.top _ _ key
    have due := h.escrow.due l ml
    have ax := v.axes ml
    have ne := (v.own l ml l ml).mpr rfl
    have special : π.Small (M+S) (w.q l) := by
      rw [←due]
      rcases edge with eq|eq
      · have b := (v.inner l ml).symm.trans ((congrArg s.desk.s.g.block eq.symm).trans bd)
        rw [←eq]
        exact marked.add (small _ ax.2 d (by rw [b,key]) (fun a => ne (by rw [←eq,←a])))
      · have b := (v.inner l ml).trans ((congrArg s.desk.s.g.block eq.symm).trans bd)
        rw [←eq,Lean.Grind.AddCommMonoid.add_comm (w.p _)]
        exact marked.add (small _ ax.1 d (by rw [b,key]) (fun a => ne (by rw [←eq,←a])))
    have normal : ∀ k∈w.cs, k≠l → w.sets k i=true → π.Small (S+S) (w.q k) := by
      intro k mk diff on
      have block := v.atKey mk on
      have block' := (v.inner k mk).symm.trans block
      obtain ⟨a,b⟩ := v.axes mk
      have test : w.sets l (w.link k).1=w.sets l (w.link k).2 :=
        Classical.byContradiction fun no => diff ((v.own l ml k mk).mp no).symm
      have neq : (w.link k).1≠(w.link k).2 := fun eq =>
        (v.own k mk k mk).mpr rfl (congrArg _ eq)
      have x := scope _ a
      have y := scope _ b
      rw [←h.escrow.due k mk]
      exact (small _ a d (by rw [block,key]) (by grind)).add
        (small _ b d (by rw [block',key]) (by grind))
    unfold height margin
    exact ((small _ m d key same).sub (exceptOne v.unique normal special)).mono (by omega)

#print axioms idle
end WordSize

