import ParityGuard
import FiveScanTree

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Doubled event times. The order of the candidate stream is independent
of field values. Only a winning tournament head is read. The first
nonzero ends the scan. The materialized order is the reference for
the stream. Cursor movement is separate from the field-query count.
-/
namespace FiveScan
open Lean.Grind ParityGuard
variable {V W K P F : Type}

structure Task (V K P F : Type) where
  g : Frame V K P
  xs : List V
  M : V → V → F
  cap : Option P

structure Outcome (V P : Type) where
  time : Option P
  misses : List (V × V)
  winner : Option (V × V)

def grid (xs : List V) (ys : List W) := xs.flatMap fun x => ys.map (x,·)

theorem inside {xs : List V} {ys : List W} {e : V × W} :
    e ∈ grid xs ys ↔ e.1 ∈ xs ∧ e.2 ∈ ys := by
  rcases e with ⟨x,y⟩
  simp [grid]

theorem extent (xs : List V) (ys : List W) :
    (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change ((ys.map (x,·)) ++ grid xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem distinct {xs : List V} {ys : List W} (dx : xs.Nodup) (dy : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dx
    change ((ys.map (x,·)) ++ grid xs ys).Nodup
    refine List.nodup_append.mpr ⟨List.Pairwise.map _ ?_ dy,ih tail,?_⟩
    · intro i j ne h
      exact ne (congrArg Prod.snd h)
    · intro i hi j hj eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
      subst j
      exact fresh (inside.mp hj).1

variable (a : Task V K P F)

def lookup (e : V × V) := if a.g.pos e.1 then a.M e.1 e.2 else a.M e.2 e.1

def Support [Field F] : Prop :=
  ∀ i j, a.M i j ≠ 0 → i ∈ a.xs ∧ j ∈ a.xs ∧ a.g.pos i = true ∧ a.g.pos j = false

def due [IntModule P] (e : V × V) := deadline a.g e.1 e.2

def Before [LT P] (t : P) := ∀ d, a.cap = some d → t < d

def below [LE P] [DecidableLE P] (t : P) :=
  match a.cap with
  | none => true
  | some d => decide (¬ d ≤ t)

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq K]

def eligible (e : V × V) :=
  decide (a.g.role e.1 = .plus ∧ (a.g.role e.2 = .plus ∨ a.g.role e.2 = .idle) ∧
    a.g.block e.1 ≠ a.g.block e.2 ∧ a.g.pos e.1 ≠ a.g.pos e.2 ∧
    ¬ a.g.h e.1 + a.g.h e.2 ≤ 0) && below a (due a e)

def earlier (e f : V × V) := decide (due a e ≤ due a f)

abbrev Lane (V : Type) := V × List V

def stream (a : Task V K P F) [IntModule P] [LE P] [DecidableLE P] [DecidableEq K]
    (s : Lane V) := (s.2.map (s.1,·)).filter (eligible a)

def nextRow (x : V) : List V → Option ((V × V) × Lane V)
  | [] => none
  | y::ys => if eligible a (x,y) then some ((x,y),(x,ys)) else nextRow x ys

def next (s : Lane V) := nextRow a s.1 s.2

theorem cursor : FiveScanTree.Cursor (next a) (stream a) := by
  rintro ⟨x,xs⟩
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : eligible a (x,y) = true
    · simp [next,nextRow,h,FiveScanTree.rest,stream]
    · simpa [next,nextRow,h,stream] using ih

def high (y : V) := decide (a.g.role y = .plus)
def heightLe (x y : V) := decide (a.g.h x ≤ a.g.h y)
def sortedAxis := a.xs.mergeSort (heightLe a)
def group (r : Bool) := (sortedAxis a).filter (fun y => high a y == r)
def lanes :=
  let plus := group a true
  let other := group a false
  a.xs.flatMap fun x => [(x,plus),(x,other)]

def levels := (2*a.xs.length).log2+1

def tournament := FiveScanTree.build (earlier a) (next a) (levels a) (lanes a)
def order := FiveScanTree.model (earlier a) (stream a) (tournament a)

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq K] in
theorem two (xs : List V) (p q : List V) :
    (xs.flatMap fun x => [(x,p),(x,q)]).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    simp; omega

theorem order_perm :
    (order a).Perm ((grid a.xs a.xs).filter (eligible a)) := by
  have e := FiveScanTree.merged (earlier a) (next a) (stream a) (cursor a)
    (levels a) (lanes a) (by rw [lanes,two]; exact Nat.le_of_lt Nat.lt_log2_self)
  have p : (group a true ++ group a false).Perm a.xs := by
    have q := List.filter_append_perm (high a) (sortedAxis a)
    have z := q.trans (List.mergeSort_perm a.xs (heightLe a))
    simpa [group] using z
  apply e.trans
  suffices ∀ xs : List V,
      ((xs.flatMap fun x => [(x,group a true),(x,group a false)]).flatMap (stream a)).Perm
      ((grid xs a.xs).filter (eligible a)) from this _
  intro xs
  unfold grid
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
      List.filter_append]
    apply List.Perm.append _ ih
    have w := (p.map (x,·)).filter (eligible a)
    rw [List.map_append,List.filter_append] at w
    exact w

theorem unique (dx : a.xs.Nodup) : (order a).Nodup :=
  (order_perm a).nodup_iff.mpr (List.filter_sublist.nodup (distinct dx dx))

variable [Field F] [DecidableEq F]

def inspect : List (V × V) → Outcome V P
  | [] => ⟨a.cap,[],none⟩
  | e::es =>
    if lookup a e = 0 then
      let q := inspect es
      {q with misses := e::q.misses}
    else ⟨some (due a e),[],some e⟩

/-- The counter measures nodes on tournament update paths. Cursor
advancement is a separate operation at the one visited leaf. -/
def walk {S : Type} (step : S → Option ((V × V) × S)) :
    Nat → FiveScanTree.Tree (V × V) S → Outcome V P × Nat
  | 0, _ => (⟨a.cap,[],none⟩,0)
  | n+1, t =>
    match FiveScanTree.top t with
    | none => (⟨a.cap,[],none⟩,0)
    | some e =>
      if lookup a e = 0 then
        let j := FiveScanTree.pop (earlier a) step t
        let q := walk step n j.1
        ({q.1 with misses := e::q.1.misses},j.2+q.2)
      else (⟨some (due a e),[],some e⟩,0)

omit [DecidableEq K] in
theorem simulates {S : Type} (step : S → Option ((V × V) × S)) (seq : S → List (V × V))
    (c : FiveScanTree.Cursor step seq) (n : Nat) (t : FiveScanTree.Tree (V × V) S)
    (ht : FiveScanTree.Good (earlier a) seq t)
    (len : (FiveScanTree.model (earlier a) seq t).length ≤ n) :
    (walk a step n t).1 = inspect a (FiveScanTree.model (earlier a) seq t) ∧
    (walk a step n t).2 ≤ (FiveScanTree.depth t + 1) * (walk a step n t).1.misses.length := by
  induction n generalizing t with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    simp [walk,nil,inspect]
  | succ n ih =>
    have head := FiveScanTree.front _ _ ht
    cases m : FiveScanTree.model (earlier a) seq t with
    | nil =>
      rw [m] at head
      simp [walk,head,inspect]
    | cons e es =>
      rw [m] at head len
      rw [walk,head,List.head?_cons,inspect]
      by_cases z : lookup a e = 0
      · obtain ⟨g,eq,d,k⟩ := FiveScanTree.serving _ _ _ c ht
        rw [m,List.tail_cons] at eq
        have rest := ih _ g (by rw [eq]; exact Nat.le_of_succ_le_succ len)
        rw [eq,d] at rest
        simp only [if_pos z,List.length_cons,rest.1,Nat.mul_succ]
        rw [rest.1] at rest
        exact ⟨trivial,by rw [Nat.add_comm]; exact Nat.add_le_add rest.2 k⟩
      · simp [z]

def measured := walk a (next a) (a.xs.length*a.xs.length) (tournament a)
def run := (measured a).1
def reads := (run a).misses.length + (run a).winner.toList.length

theorem verified : run a = inspect a (order a) ∧
    (measured a).2 ≤ (levels a + 1) * (run a).misses.length := by
  have h := FiveScanTree.built (earlier a) (next a) (stream a) (levels a) (lanes a)
  have size : (order a).length ≤ a.xs.length*a.xs.length := by
    rw [(order_perm a).length_eq,←extent a.xs a.xs]
    exact List.length_filter_le _ _
  have out := simulates a (next a) (stream a) (cursor a) _ (tournament a) h.1 size
  have dep : FiveScanTree.depth (tournament a) = levels a := h.2
  rw [dep] at out
  exact out

omit [LE P] [DecidableLE P] [DecidableEq K] in
theorem receipt (es : List (V × V)) :
    let q := inspect a es
    (∀ e ∈ q.misses, lookup a e = 0) ∧
    ((es = q.misses ∧ q.winner = none ∧ q.time = a.cap) ∨
     ∃ e tail, es = q.misses ++ e::tail ∧ lookup a e ≠ 0 ∧
       q.winner = some e ∧ q.time = some (due a e)) := by
  induction es with
  | nil => simp [inspect]
  | cons e es ih =>
    by_cases hz : lookup a e = 0
    · simp only [inspect,if_pos hz]
      refine ⟨fun f hf => ?_,?_⟩
      · rcases List.mem_cons.mp hf with rfl|m
        · exact hz
        · exact ih.1 f m
      · rcases ih.2 with ⟨eq,w,t⟩ | ⟨f,tail,eq,nz,w,t⟩
        · exact .inl ⟨congrArg (List.cons e) eq,w,t⟩
        · exact .inr ⟨f,tail,congrArg (List.cons e) eq,nz,w,t⟩
    · simp only [inspect,if_neg hz]
      exact ⟨by simp,.inr ⟨e,es,rfl,hz,rfl,rfl⟩⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]

variable [OrderedAdd P]
omit [Field F] [DecidableEq F] in
theorem sorted : (order a).Pairwise (fun e f => due a e ≤ due a f) := by
  have tr : ∀ e f g, earlier a e f = true → earlier a f g = true → earlier a e g = true := by
    simp only [earlier,decide_eq_true_eq]
    intros; grind
  have tot : ∀ e f, (earlier a e f || earlier a f e) = true := by
    simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
    intros; grind
  apply List.Pairwise.imp (R:=fun e f => earlier a e f = true)
    (fun h => _root_.of_decide_eq_true h)
  apply FiveScanTree.sorted _ _ _ (cursor a) tr tot
  intro s m
  have ht : ∀ e f g, heightLe a e f = true → heightLe a f g = true →
      heightLe a e g = true := by
    simp only [heightLe,decide_eq_true_eq]
    intros; grind
  have hh : ∀ e f, (heightLe a e f || heightLe a f e) = true := by
    simp only [heightLe,Bool.or_eq_true,decide_eq_true_eq]
    intros; grind
  have ys : (sortedAxis a).Pairwise (fun y z => a.g.h y ≤ a.g.h z) :=
    (List.pairwise_mergeSort ht hh a.xs).imp (fun h => _root_.of_decide_eq_true h)
  obtain ⟨x,_,ms⟩ := List.mem_flatMap.mp m
  have grouped : ∃ r, s = (x,group a r) := by
    rcases List.mem_cons.mp ms with eq|rest
    · exact ⟨true,eq⟩
    · exact ⟨false,List.mem_singleton.mp rest⟩
  obtain ⟨r,rfl⟩ := grouped
  have sortedY : (group a r).Pairwise (fun y z => a.g.h y ≤ a.g.h z) := ys.filter _
  unfold stream
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply sortedY.imp_of_mem
  intro y z my mz hyz
  have eqy := (List.mem_filter.mp my).2
  have eqz := (List.mem_filter.mp mz).2
  have eq : a.g.role y = .plus ↔ a.g.role z = .plus := by
    simp only [beq_iff_eq,high] at eqy eqz
    grind
  simp only [earlier,decide_eq_true_eq,due,deadline]
  grind

omit [Field F] [DecidableEq F] [IntModule P] [DecidableEq K] [OrderedAdd P] in
theorem below_iff (t : P) : below a t = true ↔ Before a t := by
  cases h : a.cap <;> simp [below,Before,h] <;> grind

structure Listed (e : V × V) : Prop where
  left : e.1 ∈ a.xs
  right : e.2 ∈ a.xs
  plus : a.g.role e.1 = .plus
  other : a.g.role e.2 = .plus ∨ a.g.role e.2 = .idle
  outside : Outside a.g e.1 e.2
  side : a.g.pos e.1 ≠ a.g.pos e.2
  positive : 0 < a.g.h e.1 + a.g.h e.2
  early : Before a (due a e)

omit [Field F] [DecidableEq F] [OrderedAdd P] in
theorem listed {e : V × V} : e ∈ order a ↔ Listed a e := by
  rw [(order_perm a).mem_iff]
  simp only [List.mem_filter,inside,eligible,Bool.and_eq_true,
    decide_eq_true_eq,below_iff]
  constructor
  · rintro ⟨⟨mi,mj⟩,⟨l,r,o,s,z⟩,early⟩
    exact ⟨mi,mj,l,r,o,s,by grind,early⟩
  · rintro ⟨mi,mj,l,r,o,s,z,early⟩
    exact ⟨⟨mi,mj⟩,⟨l,r,o,s,by grind⟩,early⟩

theorem skipped (dx : a.xs.Nodup) :
    (run a).misses.Nodup ∧
    ∀ e ∈ (run a).misses, Listed a e ∧ lookup a e = 0 ∧
      ∀ t, (run a).time = some t → due a e ≤ t := by
  have nd := unique a dx
  have ord := sorted a
  have cover : ∀ e ∈ order a, Listed a e := fun _ m => (listed a).mp m
  simp only [(verified a).1]
  obtain ⟨zeros,stop⟩ := receipt a (order a)
  rcases stop with ⟨eq,_,t⟩|⟨q,zs,eq,_,_,t⟩
  · refine ⟨eq ▸ nd,?_⟩
    intro e m
    have l := cover e (eq.symm ▸ m)
    refine ⟨l,zeros e m,?_⟩
    intro s hs
    have := l.early s (t.symm.trans hs)
    grind
  · rw [eq] at nd ord
    refine ⟨(List.nodup_append.mp nd).1,?_⟩
    intro e m
    have l := cover e (eq.symm ▸ List.mem_append_left _ m)
    refine ⟨l,zeros e m,?_⟩
    intro s hs
    have := Option.some.inj (hs.symm.trans t)
    exact this.symm ▸ (List.pairwise_append.mp ord).2.2 e m q List.mem_cons_self

theorem spent (dx : a.xs.Nodup) {e : V × V} (m : e ∈ (run a).misses)
    {δ : P} (step : (run a).time = some (δ+δ)) :
    (advance a.g δ).h e.1 + (advance a.g δ).h e.2 ≤ 0 := by
  obtain ⟨l,_,paid⟩ := (skipped a dx).2 e m
  have bound := paid _ step
  have f := l.plus
  rcases l.other with r|r <;> simp [advance,move,due,deadline,f,r] at bound ⊢ <;> grind

omit [DecidableEq F] [DecidableEq K] [DecidableLE P] in
theorem fires {e : V × V} (l : Listed a e) (nz : lookup a e ≠ 0) :
    Fires a.g (fun t => a.cap = some t) a.M (due a e) := by
  have out := l.outside
  have z := l.positive
  have p := l.plus
  apply Or.inr
  by_cases f : a.g.pos e.1 = true
  · refine ⟨e.1,e.2,⟨out,z,?_⟩,rfl,by simpa [lookup,f] using nz⟩
    unfold Converging; rcases l.other with r|r <;> grind
  · refine ⟨e.2,e.1,⟨Ne.symm out,by grind,?_⟩,?_,by simpa [lookup,f] using nz⟩
    · unfold Converging; rcases l.other with r|r <;> grind
    · unfold due deadline
      rcases l.other with r|r <;> simp [p,r] <;> grind

omit [DecidableEq F] in
theorem covers (live : Support a) {t : P}
    (actual : Fires a.g (fun s => a.cap = some s) a.M t) (early : Before a t) :
    ∃ e ∈ order a, due a e = t ∧ lookup a e ≠ 0 := by
  rcases actual with cap|⟨i,j,⟨out,z,c⟩,rfl,nz⟩
  · have := early _ cap; grind
  obtain ⟨mi,mj,pi,pj⟩ := live i j nz
  by_cases plus : a.g.role i = .plus
  · have other : a.g.role j = .plus ∨ a.g.role j = .idle := by unfold Converging at c; grind
    exact ⟨(i,j),(listed a).mpr ⟨mi,mj,plus,other,out,by simp [pi,pj],z,early⟩,
      rfl,by simpa [lookup,pi] using nz⟩
  · have r : a.g.role i = .idle ∧ a.g.role j = .plus := by unfold Converging at c; grind
    have eq : due a (j,i) = deadline a.g i j := by simp [due,deadline,r.1,r.2]; grind
    refine ⟨(j,i),(listed a).mpr ⟨mj,mi,r.2,.inr r.1,Ne.symm out,by simp [pj,pi],
      ?_,by rw [eq]; exact early⟩,eq,by simpa [lookup,pj] using nz⟩
    change 0 < a.g.h j + a.g.h i
    grind

theorem minimum (live : Support a) {t : P}
    (actual : Fires a.g (fun s => a.cap = some s) a.M t) :
    ∃ u, (run a).time = some u ∧ u ≤ t := by
  simp only [(verified a).1]
  obtain ⟨zeros,stop⟩ := receipt a (order a)
  by_cases early : Before a t
  · obtain ⟨e,m,eq,nz⟩ := covers a live actual early
    rcases stop with ⟨h,_,_⟩|⟨q,tail,h,_,_,w⟩
    · exact False.elim (nz (zeros e (h ▸ m)))
    have ord := sorted a
    rw [h] at m ord
    have m' := (List.mem_append.mp m).resolve_left (fun no => nz (zeros e no))
    refine ⟨due a q,w,?_⟩
    rw [←eq]
    rcases List.mem_cons.mp m' with rfl|m'
    · grind
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 e m'
  · unfold Before at early
    obtain ⟨d,h⟩ := Classical.not_forall.mp early
    obtain ⟨cap,late⟩ := Classical.not_imp.mp h
    rcases stop with ⟨_,_,w⟩|⟨q,tail,h,_,_,w⟩
    · exact ⟨d,w.trans cap,by grind⟩
    · have m : q ∈ order a := h.symm ▸ List.mem_append_right _ List.mem_cons_self
      have := ((listed a).mp m).early _ cap
      exact ⟨due a q,w,by grind⟩

theorem correct (live : Support a) {t : P} (h : (run a).time = some t) :
    First a.g (fun s => a.cap = some s) a.M t := by
  refine ⟨?_,?_⟩
  · rw [(verified a).1] at h
    rcases (receipt a (order a)).2 with ⟨_,_,w⟩|⟨q,tail,eq,nz,_,w⟩
    · exact .inl (w.symm.trans h)
    · have m : q ∈ order a := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
      rw [Option.some.inj (h.symm.trans w)]
      exact fires a ((listed a).mp m) nz
  · intro s hs
    obtain ⟨u,hu,hmin⟩ := minimum a live hs
    exact Option.some.inj (hu.symm.trans h) ▸ hmin

theorem impossible (live : Support a) (h : (run a).time = none) :
    ∀ t, ¬ Fires a.g (fun s => a.cap = some s) a.M t := by
  intro t ht
  obtain ⟨u,hu,_⟩ := minimum a live ht
  rw [h] at hu
  contradiction

#print axioms inside
#print axioms extent
#print axioms distinct
#print axioms cursor
#print axioms two
#print axioms order_perm
#print axioms unique
#print axioms simulates
#print axioms verified
#print axioms receipt
#print axioms sorted
#print axioms below_iff
#print axioms listed
#print axioms skipped
#print axioms spent
#print axioms fires
#print axioms covers
#print axioms minimum
#print axioms correct
#print axioms impossible
end FiveScan
