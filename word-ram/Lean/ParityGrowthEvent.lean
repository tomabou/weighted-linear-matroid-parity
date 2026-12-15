import ParityGrowthRun
import ParityPriceOffset
import ParityExplore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
From the computed greedy table and the first dual event to the actual
sender dictionaries. The common shift can be a half-digit. A reserved
blank digit makes all keys integral, including keys at neutral lines.
-/
namespace ParityGrowthEvent
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPriceEvent ParityPriceRead ParityCollision ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderScan ParityPriceMotion

variable {F P : Type} (u : Input F P)

theorem position (k : Nat) (hk : k ∈ ids u) (v : Int) :
    ParityRoute.code (digit k v) (ledger u) = 32 * (v * 32^k) := by
  have lt := List.mem_range.mp hk
  have eq := ParityPriceDigits.digit _ _ 0 v lt
  rw [Nat.zero_add,←List.range_eq_range'] at eq
  rw [ledger,ParityRoute.code,show digit k v (u.g+u.m/2) = 0 from if_neg (by omega)]
  rw [Int.zero_add,ids]
  exact congrArg (32*·) eq

variable [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [Field F] [DecidableEq F] (sc : Scalars P) {t : ParityInit.Table Nat F}
  {δ : Lex P} (e : Event u sc t δ)

abbrev base (B : List Nat) := ParityPriceDigits.initial u sc B
abbrev price (B : List Nat) (δ : Lex P) := (advance (base u sc B) δ).h

omit [Field F] [DecidableEq F] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] in
theorem role (B : List Nat) (δ : Lex P) (x : Nat) :
    (frame u B (price u sc B δ) ParityGrowth.start).role x = (base u sc B).role x := by
  simp only [frame,ParityGrowth.start,base,ParityPriceDigits.initial,ParityPriceDigits.role,
    ParityPriceDigits.count,ids,ParityGrowth.source,List.mem_range]
  split <;> grind

def coeff (B : List Nat) (x : Nat) := (32:Int) * (sign B x * 32^(x/2))

/-- A reader sufficiently fine for both two-sender and mixed events. -/
structure Readable (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (δ : Lex P) (unit : Scalars P) : Prop where
  origin : ∀ x, Enc unit ((base u sc t.B).h x) (coeff t.B x)
  elapsed : ∃ z, Enc unit δ z

variable {unit : Scalars P} (r : Readable u sc t δ unit)

omit [Field F] [DecidableEq F] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] in
include r in
theorem seen (x : Nat) : ∃ z, Enc unit (price u sc t.B δ x + δ) z := by
  obtain ⟨z,hz⟩ := r.elapsed
  have hx := r.origin x
  change ∃ n, Enc unit (move ((base u sc t.B).role x) ((base u sc t.B).h x) δ + δ) n
  cases b : (base u sc t.B).role x with
  | plus =>
    rw [move,show (base u sc t.B).h x - δ + δ = (base u sc t.B).h x by grind]
    exact ⟨_,hx⟩
  | idle => exact ⟨_,ParityPriceRead.add unit hx hz⟩
  | minus => exact ⟨_,ParityPriceRead.add unit (ParityPriceRead.add unit hx hz) hz⟩

include r in
omit [Field F] [DecidableEq F] in
theorem ordinary (x : Nat) (idle : ParityGrowth.source t.B (x/2) = false) {z : Int} (hz : Enc unit δ z) :
    read unit (price u sc t.B δ x + δ) = coeff t.B x + z := by
  have hx : (base u sc t.B).role x = .idle := by
    unfold ParityGrowth.source at idle
    simp [base,ParityPriceDigits.initial,ParityPriceDigits.role,idle]
  change read unit (move ((base u sc t.B).role x) ((base u sc t.B).h x) δ + δ) = _
  rw [hx,move]
  exact decode unit (ParityPriceRead.add unit (r.origin x) hz)

include r in
omit [Field F] [DecidableEq F] in
theorem normal (k : Nat) (hk : k ∈ ids u) (hn : ParityGrowth.source t.B k = false) :
    read unit (price u sc t.B δ (2*k) + δ) + read unit (price u sc t.B δ (2*k+1) + δ)
      - read unit (δ+δ) =
    ParityRoute.code (digit k (2*sign t.B (2*k))) (ledger u) := by
  obtain ⟨z,hz⟩ := r.elapsed
  have p : 2*k/2=k := by omega
  have q : (2*k+1)/2=k := by omega
  have eq : sign t.B (2*k+1) = sign t.B (2*k) := by
    simp only [ParityGrowth.source,ParityDefect.single,ParityCode.pair,sign] at hn ⊢
    by_cases a : 2*k ∈ t.B <;> by_cases b : 2*k+1 ∈ t.B <;> simp_all
  rw [ordinary u sc r _ (by rw [p,hn]) hz,ordinary u sc r _ (by rw [q,hn]) hz,
    decode unit (ParityPriceRead.add unit hz hz),position u k hk]
  rw [coeff,coeff,p,q,eq,Int.mul_assoc]
  omega

noncomputable def chart (e : Event u sc t δ) (r : Readable u sc t δ unit) :
    Chart u t.B (price u sc t.B δ) (graph u sc t δ) where
  value x := read unit (x+δ)
  shift := read unit (δ+δ)
  confined := by
    rintro d ⟨k,hk,_,rfl⟩
    exact ⟨k,(enabled u t _ hk).2,fun i hi => _root_.of_decide_eq_true hi⟩
  rev := by
    rintro i j ⟨edge,eq⟩
    refine ⟨Or.symm edge,?_⟩
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm,eq]
  paired := by
    rintro i j ne ⟨_,eq⟩
    obtain ⟨_,hi⟩ := seen u sc r i
    obtain ⟨_,hj⟩ := seen u sc r j
    exact shift unit hi hj ((boundary u sc e i j ne).mp eq)
  src := by
    intro x hx hs
    have a : (base u sc t.B).role x = .plus :=
      (ParityPriceDigits.active u).mpr ⟨List.mem_range.mp hx,hs⟩
    change read unit (move ((base u sc t.B).role x) ((base u sc t.B).h x) δ + δ) = _
    rw [a,move,show (base u sc t.B).h x - δ + δ = (base u sc t.B).h x by grind,
      decode unit (r.origin x), position u _ hx]
    rfl
  norm := normal u sc r


open ParityPriceOffset

include e in
theorem fine : Readable u sc t δ (tiny sc) :=
  ⟨origin u sc _ (scaled sc) t.B, time u sc e _ (scaled sc)⟩

noncomputable def book (e : Event u sc t δ) := chart u sc e (fine u sc e)

abbrev legal (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (δ : Lex P) (s : State) :=
  Law u t.B (price u sc t.B δ) (graph u sc t δ) s

variable (v : Valid u sc t) (s : State) (a : legal u sc t δ s)

def widen (e : Event u sc t δ) : ParityTight.Dual (graph u sc t δ)
    (ParityNonzero.edge t.M (t.B++([]++[])) (t.N++([]++[]))) Nat (Lex P) where
  h := (dual u sc e).h
  S := (dual u sc e).S
  q := (dual u sc e).q
  cs := (dual u sc e).cs
  nonneg := (dual u sc e).nonneg
  feasible := by simpa using (dual u sc e).feasible
  edge := by simpa using (dual u sc e).edge
  pos := (dual u sc e).pos

noncomputable def panel (e : Event u sc t δ) (s : State) (a : legal u sc t δ s) :
    ParityExplore.Panel F (Lex P) where
  B := t.B
  N := t.N
  D := []
  E := []
  U := []
  W := []
  M := t.M
  K := fun _ _ => 0
  g := frame u t.B (price u sc t.B δ) s
  units := units (book u sc e) a
  graph := graph u sc t δ
  atlas := atlas (book u sc e) a
  dual := widen u sc e
  pts := pts u

include v in
theorem valid : ParityExplore.Valid u (panel u sc e s a) := by
  refine ⟨v.part,?_,?_,live u t.B (price u sc t.B δ) s,funext (fun i => (e.speed i).symm),
    ?_,localPorts (book u sc e) a,marks (book u sc e) a,real (book u sc e) a,v.rep⟩
  · simpa [ParityExplore.axis,ParityExplore.X,ParityExplore.Y,panel]
      using v.part.nodup_iff.mp (ParityPad.nd u)
  · simpa [ParityExplore.X,ParityExplore.Y,panel] using v.panel
  · intro k _ i j hi hj
    have x : i/2 = k := _root_.of_decide_eq_true hi
    have y : j/2 = k := _root_.of_decide_eq_true hj
    exact x.trans y.symm

variable [DecidableEq P]
theorem meet_eq : ParityExplore.meet (panel u sc e s a) =
    ParitySenderScan.find (atlas (book u sc e) a) (dual u sc e) (pts u) := by
  simp only [ParityExplore.meet,panel,find]
  congr 1
  funext z
  simp only [check,widen,List.append_nil]
  congr 1

abbrev starter (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) (δ : Lex P) :
    legal u sc t δ ParityGrowth.start := initial _ _ _ _

noncomputable def first (e : Event u sc t δ) :=
  panel u sc e ParityGrowth.start (starter u sc t δ)

include v in
omit [DecidableEq P] in
theorem first_valid : ParityExplore.Valid u (first u sc e) := valid u sc e v _ _

def Direct (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) (δ : Lex P) :=
  ∃ i j, Strong (base u sc t.B) i j ∧ (graph u sc t δ).edge i j

include v in
theorem finish (direct : Direct u sc t δ) :
    let p := first u sc e
    ∃ x y, ParityExplore.meet p = some (x,y) ∧ root p.units x ≠ root p.units y ∧
      path p.atlas x y ⊆ ends (lines u) := by
  let p := first u sc e
  have val := first_valid u sc e v
  have off := ParityExplore.dis val
  cases m : ParityExplore.meet p with
  | none =>
    obtain ⟨i,j,⟨ne,si,sj⟩,edge⟩ := direct
    have miss := (missed p.atlas p.dual off val.live).mp m
    exact False.elim (miss i j ⟨ne,(role u sc t.B δ i).trans si,
      (role u sc t.B δ j).trans sj⟩ edge)
  | some xy =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨⟨ne,sx,sy⟩,_,_⟩ := found p.atlas p.dual off m
    refine ⟨x,y,m,?_,path_in (book u sc e) (starter u sc t δ) sx sy⟩
    have l : root p.units x = p.g.block x := (root_iff sx).mp (.stop rfl)
    have r : root p.units y = p.g.block y := (root_iff sy).mp (.stop rfl)
    exact fun eq => ne (l.symm.trans (eq.trans r))

#print axioms position
#print axioms role
#print axioms seen
#print axioms ordinary
#print axioms normal
#print axioms fine
#print axioms valid
#print axioms meet_eq
#print axioms first_valid
#print axioms finish
end ParityGrowthEvent
