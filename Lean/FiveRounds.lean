import FiveRoundsLedger
import FiveRoundsWork

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Search ledger for one augmentation period. Only consecutive searches
with unchanged units need a numerical Graft history. The frame is the
visible search boundary, while the table itself can include hidden
coordinates with arbitrary prices. No height transport on those
coordinates is used.
-/
namespace FiveRounds
open Lean.Grind ParityGuard FiveRoundsWork FiveRoundsLedger
variable {F Q : Type} {n : Nat}

structure Layout where
  block : Nat → Nat
  pos : Nat → Bool
  live : Nat → Bool
  left : Nat → Bool
  bud : Nat → Option Nat
  strip : Nat → List Nat

def flip : Role → Role
  | .plus => .minus
  | .minus => .plus
  | .idle => .idle

/-- Left/right for lines, internal/external for normal units. A sealed
unit with no bud is a source. For an old reconstruction parent only
the internal root is visible. -/
def classify (u : Layout) (i : Nat) (t : Tag) : Role :=
  if u.live i then
    match t with
    | .line r => if u.left i then r else flip r
    | .normal r => if u.bud (u.block i) = some i then flip r else r
    | .source | .parent => .plus
    | .sealed => if u.bud (u.block i) = some i then .minus else .plus
  else .idle

def boundary [Field F] (u : Layout) (A : Table F) (i j : Nat) :=
  if u.live i ∧ u.live j then A i j else 0

structure Search (F Q : Type) where
  before : Ledger
  after : Ledger
  events : List Action
  last : Pass Q
  beforeJoin : Nat → Pass Q
  selfChecks : List Nat
  layout : Layout
  initial : Table F
  out : Table F
  jobs : List Batch
  owner : Nat → Nat
  seen : List Nat
  terminal : Bool

def Search.g (s : Search F Q) := s.last.g

def interrupted (f : Nat → Pass Q) : Action → Option (Pass Q)
  | .join i _ => some (f i)
  | _ => none

def scans (s : Search F Q) := s.events.filterMap (interrupted s.beforeJoin) ++ [s.last]

theorem scan_count (s : Search F Q) : (scans s).length = count s.events + 1 := by
  have aux (es : List Action) :
      (es.filterMap (interrupted s.beforeJoin)).length = count es := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      rw [List.filterMap_cons]
      cases a <;> simp [count,joined,interrupted] at * <;> omega
  simp [scans,aux]

variable [Field F] [IntModule Q] {s a b : Search F Q}

/-- The nontrivial numerical requirements concern only a search with
no mark and no terminal outcome. Each positive normal unit has been
entered (and therefore grafted) on this search. -/
structure Fixed (s : Search F Q) : Prop where
  exactRun : s.out = FiveRoundsWork.run s.initial s.jobs
  history : Taken s.g s.owner s.seen s.initial s.jobs
  blocks : s.g.block = s.layout.block
  flags : ∀ i r, r ≠ .idle →
    (s.g.role i = r ↔ ∃ t, (s.layout.block i,t) ∈ s.after ∧ classify s.layout i t = r)
  recipient : ∀ j ∈ s.jobs, s.layout.bud (s.layout.block j.d) = some j.d ∧
    j.row = s.layout.pos j.d ∧ j.body = s.layout.strip j.d
  coverage : ∀ i, s.g.role i = .minus → s.layout.bud (s.layout.block i) = some i →
    ∃ j ∈ s.jobs, j.d = i

structure Valid (n : Nat) (s : Search F Q) : Prop where
  edit : Moves s.before s.after s.events
  index : ∀ p ∈ scans s, Indexed n p
  source : s.selfChecks.Nodup
  bound : ∀ i ∈ s.selfChecks, i < n
  terminalRoot : s.terminal = true → s.last.axis ≠ []
  targets : Visits n s.owner s.seen s.jobs
  stable : s.events = [] → s.terminal = false → Fixed s
  closed : s.terminal = false → Closed s.g (boundary s.layout s.out)

theorem visible_role (h : Fixed s) (i : Nat) (r : s.g.role i ≠ .idle) :
    s.layout.live i = true := by
  obtain ⟨t,_,e⟩ := (h.flags _ _ r).mp rfl
  cases m : s.layout.live i with
  | true => rfl
  | false => exact False.elim (r (by simpa [classify,m] using e.symm))

/-- A cap is named by the negative unit or reconstruction parent
whose residual value becomes zero. -/
def capTime (cap : Option (Nat × Q)) := cap.map fun c => c.2 + c.2

def SameLayout (a b : Search F Q) (δ : Q) : Prop :=
  b.layout = a.layout ∧ b.initial = a.out ∧
    ∀ i, a.layout.live i = true → b.g.h i = (advance a.g δ).h i

theorem signs (h : Fixed a) (k : Fixed b) (layout : b.layout = a.layout)
    (perm : a.after.Perm b.after) : b.g.role = a.g.role := by
  funext i
  have l (r) (ne : r ≠ Role.idle) : b.g.role i = r ↔ a.g.role i = r := by
    rw [k.flags _ _ ne,h.flags _ _ ne,layout]
    exact exists_congr fun _ => and_congr_left' perm.mem_iff.symm
  have := l .plus (by decide)
  have := l .minus (by decide)
  cases p : a.g.role i <;> cases q : b.g.role i <;> simp_all

theorem recipients (h : Fixed a) (k : Fixed b) (layout : b.layout = a.layout)
    (r : b.g.role = a.g.role) : SameRecipients a.jobs b.jobs := by
  intro c hc
  have neg := (facts k.history _ hc).2.1
  obtain ⟨d,row,body⟩ := k.recipient _ hc
  rw [r] at neg
  rw [layout] at d row body
  obtain ⟨j,m,e⟩ := h.coverage _ neg d
  obtain ⟨_,p,q⟩ := h.recipient j m
  exact ⟨j,m,by rw [p,e,row],e,by rw [body,q,e]; exact fun _ mi => mi⟩

theorem lift_history {δ : Q} (k : Fixed b) (h : SameLayout a b δ)
    (role : b.g.role = a.g.role) : Taken (advance a.g δ) b.owner b.seen a.out b.jobs := by
  have key (i) (r : b.g.role i ≠ .idle) : b.g.h i = (advance a.g δ).h i :=
    h.2.2 _ (h.1 ▸ visible_role k i r)
  rw [←h.2.1]
  have aux {seen} {A : Table F} {bs} (p : Taken b.g b.owner seen A bs) :
      Taken (advance a.g δ) b.owner seen A bs := by
    induction p with
    | nil => exact .nil _ _
    | next prior send neg nz tie _ ih =>
      rw [key _ (by rw [send]; decide),key _ (by rw [neg]; decide)] at tie
      rw [role] at send neg
      exact .next prior send neg nz tie ih
  exact aux k.history

theorem unchanged {δ : Q} (h : Valid n a) (u : Fixed a) (v : Fixed b)
    (layout : SameLayout a b δ) (perm : a.after.Perm b.after) : b.out = a.out := by
  obtain ⟨chart⟩ := (h.index a.last (by simp [scans])).chart
  have r := signs u v layout.1 perm
  have later := lift_history v layout r
  rw [u.exactRun] at later
  rw [v.exactRun,layout.2.1,u.exactRun]
  exact repeat_inert (unique_from_paths chart) δ h.targets u.history
    (recipients u v layout.1 r) later

theorem carry_closed {δ : Q} (u : Fixed a) (v : Fixed b)
    (layout : SameLayout a b δ) (perm : a.after.Perm b.after) (eq : b.out = a.out)
    (closed : Closed b.g (boundary b.layout b.out)) :
    Closed (advance a.g δ) (boundary a.layout a.out) := by
  have role := signs u v layout.1 perm
  have blocks : b.g.block = a.g.block := by rw [v.blocks,layout.1,u.blocks]
  rw [layout.1,eq] at closed
  intro i j out conv zero
  by_cases live : a.layout.live i ∧ a.layout.live j
  · refine closed i j ?_ ?_ ?_
    · simpa only [Outside,blocks,advance] using out
    · simpa only [Converging,role,advance] using conv
    rw [layout.2.2 _ live.1,layout.2.2 _ live.2]
    exact zero
  exact if_neg live

variable [LE Q] [LT Q]

structure Tick (a b : Search F Q) (δ : Q) (cap : Option (Nat × Q)) : Prop where
  first : First a.g (fun t => capTime cap = some t) (boundary a.layout a.out) (δ+δ)
  retire : ∀ j q, cap = some (j,q) → q-δ = 0 → Action.drop j ∈ b.events
  static : a.events = [] → b.events = [] → SameLayout a b δ

/-- Switching regions can itself retire an old parent. In the same
region use the actual first trigger of the dual update. -/
structure Link (a b : Search F Q) : Prop where
  carry : a.after = b.before
  openPrev : a.terminal = false
  step : b.terminal = false →
    (∃ j, Action.drop j ∈ b.events) ∨ ∃ δ cap, Tick a b δ cap

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem no_consecutive (h : Valid n a) (k : Valid n b) (link : Link a b)
    (endB : b.terminal = false) : a.events ≠ [] ∨ b.events ≠ [] := by
  by_cases qa : a.events = []
  · right
    intro qb
    rcases link.step endB with ⟨j,m⟩|⟨δ,cap,tick⟩
    · simp [qb] at m
    have no : ¬ capTime cap = some (δ+δ) := by
      intro limit
      cases cap with
      | none => simp [capTime] at limit
      | some p =>
        have eq : p.2+p.2 = δ+δ := Option.some.inj limit
        have m := tick.retire p.1 p.2 rfl (by grind)
        simp [qb] at m
    have u := h.stable qa link.openPrev
    have v := k.stable qb endB
    have perm : a.after.Perm b.after := link.carry.symm ▸ (account k.edit).2 qb
    have layout := tick.static qa qb
    have eq := unchanged h u v layout perm
    exact update_opens tick.first.1 no (carry_closed u v layout perm eq (k.closed endB))
  exact .inl qa

def spent (xs : List (Search F Q)) := (xs.map fun s => debit s.events).sum
def joins (xs : List (Search F Q)) := (xs.map fun s => count s.events).sum
def arity (xs : List (Search F Q)) := (xs.map fun s => width s.events).sum
def grafts (xs : List (Search F Q)) := (xs.map fun s => (cells s.jobs).length).sum

inductive Series (n : Nat) : List (Search F Q) → Prop where
  | nil : Series n []
  | one {s : Search F Q} (h : Valid n s) : Series n [s]
  | step {a b : Search F Q} {ys} (h : Valid n a) (l : Link a b)
      (rest : Series n (b::ys)) : Series n (a::b::ys)

variable {xs : List (Search F Q)}

def Phase (n : Nat) (xs : List (Search F Q)) :=
  Series n xs ∧ ∀ a ys, xs = a::ys → Start n a.before

/-- External search followed by reconstruction. The latter has one
ledger for *all* old parents, including currently deferred subtrees. -/
def Period (n : Nat) (xs : List (Search F Q)) :=
  ∃ outer inner, xs = outer ++ inner ∧ Phase n outer ∧ Phase n inner

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem first_valid (h : Series n (a::xs)) : Valid n a := by
  cases h with
  | one v => exact v
  | step v _ _ => exact v

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem telescope (h : Series n (a::xs)) : spent (a::xs) ≤ fuel a.before := by
  induction xs generalizing a with
  | nil =>
    have := (account (first_valid h).edit).1
    simp [spent]
    omega
  | cons b ys ih =>
    cases h with
    | step v l tail =>
      have e := (account v.edit).1
      rw [l.carry] at e
      have t := ih tail
      change debit a.events + spent (b::ys) ≤ fuel a.before
      omega

theorem intervals (h : Series n (a::xs)) :
    (a::xs).length + debit a.events ≤ 2*spent (a::xs) + 1 + n := by
  induction xs generalizing a with
  | nil =>
    simp [spent]
    omega
  | cons b ys ih =>
    cases h with
    | step v l tail =>
      have w := first_valid tail
      have t := ih tail
      change (b::ys).length + 1 + debit a.events ≤
        2*(debit a.events + spent (b::ys)) + 1 + n
      cases endB : b.terminal with
      | true =>
        have endList : ys = [] := by
          cases tail with
          | one => rfl
          | step _ link _ => exact False.elim (by have := link.openPrev; simp_all)
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (w.terminalRoot endB)
        have := (w.index b.last (by simp [scans])).bounded i hi
        rw [endList]
        simp only [List.length_cons,List.length_nil]
        omega
      | false =>
        rcases no_consecutive v w l endB with p|q
        · have := paid p
          omega
        have := paid q
        omega

theorem per_phase (h : Phase n xs) : spent xs ≤ 9*n ∧ xs.length ≤ 19*n+1 := by
  cases xs with
  | nil => simp [spent]
  | cons a xs =>
    have := intervals h.1
    have := telescope h.1
    have := initial (h.2 a xs rfl)
    omega

theorem search_count (h : Period n xs) : spent xs ≤ 18*n ∧ xs.length ≤ 38*n+2 := by
  obtain ⟨outer,inner,rfl,h,k⟩ := h
  have ho := per_phase h
  have hi := per_phase k
  simp [spent] at *
  omega

variable [DecidableEq Q]

def probes (xs : List (Search F Q)) :=
  (xs.map fun s => lookups (scans s) + s.selfChecks.length).sum

omit [LE Q] [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem inspected (h : Valid n a) :
    lookups (scans a) + a.selfChecks.length ≤ (2 + count a.events)*n := by
  have p := passes h.index
  have q := small h.source h.bound
  rw [scan_count,Nat.add_mul,Nat.one_mul] at p
  rw [Nat.add_mul]
  omega

omit [DecidableEq Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem each_valid (h : Series n xs) : ∀ s ∈ xs, Valid n s := by
  induction h with
  | nil => simp
  | one v => simpa using v
  | step v _ _ ih =>
    intro s m
    rcases List.mem_cons.mp m with rfl|tail
    · exact v
    exact ih _ tail

omit [LE Q] [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem aggregate (all : ∀ s ∈ xs, Valid n s) :
    joins xs ≤ spent xs ∧ arity xs ≤ 2*spent xs ∧
    probes xs ≤ (2*xs.length + joins xs)*n ∧ grafts xs ≤ xs.length*n := by
  induction xs with
  | nil => simp [joins,spent,arity,probes,grafts]
  | cons a xs ih =>
    have v := all a List.mem_cons_self
    obtain ⟨j,k,p,q⟩ := ih (fun _ m => all _ (List.mem_cons_of_mem _ m))
    have u := inspected v
    have t := charge v.targets
    have e := estimates a.events
    change count a.events + joins xs ≤ debit a.events + spent xs ∧
      width a.events + arity xs ≤ 2*(debit a.events + spent xs) ∧
      lookups (scans a) + a.selfChecks.length + probes xs ≤
        (2*(xs.length+1) + (count a.events + joins xs))*n ∧
      (cells a.jobs).length + grafts xs ≤ (xs.length+1)*n
    rw [show 2*(xs.length+1) + (count a.events + joins xs) =
          (2 + count a.events) + (2*xs.length + joins xs) by omega,
        Nat.add_mul (2 + count a.events) (2*xs.length + joins xs) n,Nat.add_mul xs.length 1 n,Nat.one_mul]
    omega

theorem total {n : Nat} {xs : List (Search F Q)} (h : Period n xs) :
    xs.length ≤ 64*n+2 ∧ joins xs ≤ 32*n ∧ arity xs ≤ 64*n ∧
    probes xs ≤ (160*n+4)*n ∧ grafts xs ≤ (64*n+2)*n := by
  have len := search_count h
  obtain ⟨outer,inner,rfl,u,v⟩ := h
  have all : ∀ s ∈ outer ++ inner, Valid n s := by
    intro s m
    exact (List.mem_append.mp m).elim (each_valid u.1 s) (each_valid v.1 s)
  obtain ⟨j,k,p,q⟩ := aggregate all
  exact ⟨by omega,by omega,by omega,
    Nat.le_trans p (Nat.mul_le_mul_right n (by omega)),Nat.le_trans q (Nat.mul_le_mul_right n (by omega))⟩

#print axioms scan_count
#print axioms visible_role
#print axioms signs
#print axioms recipients
#print axioms lift_history
#print axioms unchanged
#print axioms carry_closed
#print axioms no_consecutive
#print axioms first_valid
#print axioms telescope
#print axioms intervals
#print axioms per_phase
#print axioms search_count
#print axioms inspected
#print axioms each_valid
#print axioms aggregate
#print axioms total
end FiveRounds
