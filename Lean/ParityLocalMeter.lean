import ParityLocalLane

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A measured reference trial. The only work summed here is the
prospective cost of the corrections actually used by the evaluator,
plus other price streams supplied in sorted order. The number of
weighted pivot rounds in *each* trial is also bounded. -/
namespace ParityLocalMeter
open Lean.Grind ParityProjection ParityGuard ParityLocalCut ParityLocalPivot ParityLocal
  ParityLocalLane ParityLocalSelect
variable {P K V F : Type}

structure Log (V : Type) where
  corrections : List (Op V)
  other : Nat
  pivots : Nat

def bill (fee : Op V → Nat) (r : Log V) := (r.corrections.map fee).sum + r.other

structure Job (V K P F : Type) where
  frame : Frame V K P
  input : V → V → F
  universeV : List V
  caps : List P
  ops : List (Op V)
  fee : Op V → Nat
  other : Lanes P

variable [IntModule P] [LE P] [Std.IsLinearOrder P] [DecidableLE P] (j : Job V K P F)

def rows := lane j.frame.h (earliest j.caps) j.fee j.ops :: j.other

omit [Std.IsLinearOrder P] in
theorem sorted_rows (hs : Ordered j.frame j.ops) (ho : ordered j.other) :
    ordered (rows j) := by
  intro xs hx
  rcases List.mem_cons.mp hx with e|h
  · subst xs; exact lane_sorted hs _ _
  · exact ho xs h

def record (q : Option P) (count : Nat) : Log V where
  corrections := dev j.frame.h (earliest j.caps) q j.ops
  other := spent j.other.flatten q
  pivots := count

omit [Std.IsLinearOrder P] in
theorem record_price (q : Option P) (count : Nat) :
    bill j.fee (record j q count) = spent (rows j).flatten q := by
  simp only [bill,record,payment,rows,List.flatten_cons,spent,ParityLocalLane.add]

variable [DecidableEq V] [Field F] [DecidableEq K] [DecidableEq F]

def answer (q : Option P) (r : Log V) :=
  evaluate j.frame j.input j.universeV j.caps q r.corrections

def refProbe := clipped j.frame j.input j.universeV j.caps j.ops

theorem same_probe (hs : Ordered j.frame j.ops) (q : Option P) (n : Nat) :
    answer j q (record j q n) = refProbe j q :=
  evaluate_eq hs _ _ _ _

def run : Nat → Nat → Option P × List (Log V)
  | 0,b =>
    let z := firstOver (rows j) b
    let r := record j z.1 z.2
    (answer j z.1 r,[r])
  | k+1,b =>
    let z := firstOver (rows j) b
    let r := record j z.1 z.2
    let y := answer j z.1 r
    if retry z.1 y then
      let w := run k (max (2*b) (due (rows j).flatten z.1))
      (w.1,r::w.2)
    else (y,[r])

def Short (n : Nat) (rs : List (Log V)) := ∀ r ∈ rs, logBound n r.pivots

theorem refinement (hs : Ordered j.frame j.ops) (ho : ordered j.other) (k b : Nat) :
    ((run j k b).1, (run j k b).2.map (bill j.fee)) =
      loop (rows j).flatten (refProbe j) k b ∧
    Short (positions (rows j)) (run j k b).2 := by
  induction k generalizing b with
  | zero =>
    obtain ⟨e,l⟩ := firstOver_eq (sorted_rows j hs ho) b
    simp only [run,loop,e,same_probe j hs,List.map_cons,List.map_nil,record_price]
    refine ⟨trivial,?_⟩
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact l
  | succ k ih =>
    obtain ⟨e,l⟩ := firstOver_eq (sorted_rows j hs ho) b
    simp only [run,loop,e,same_probe j hs]
    split
    · have h := ih (max (2*b) (due (rows j).flatten (cut (rows j).flatten b)))
      rw [← h.1]
      simp only [List.map_cons,record_price]
      refine ⟨trivial,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with eq|tail
      · subst r; exact l
      · exact h.2 r tail
    · simp only [List.map_cons,List.map_nil,record_price]
      refine ⟨trivial,?_⟩
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact l

def measured := run j (due (rows j).flatten none) 1

variable [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P]
  {g : Frame V K P} {A : V → V → F} {vs : List V}

def build (g : Frame V K P) (A : V → V → F) (vs ds pts : List V) (caps : List P)
    (fee : Op V → Nat) (other : Lanes P) : Job V K P F :=
  ⟨g,A,vs,caps,schedule g A (byList g ds pts) pts,fee,other⟩

omit [OrderedAdd P] in
theorem exact_eval (g : Frame V K P) (A : V → V → F) (vs ds pts : List V)
    (caps : List P) (fee : Op V → Nat) {other : Lanes P} (ho : ordered other) :
    let d := build g A vs ds pts caps fee other
    let r := measured d
    (r.1,r.2.map (bill fee)) = actual g A ds pts vs caps (rows d).flatten ∧
    Short (positions (rows d)) r.2 := by
  intro d _
  exact refinement d (scheduled_order _ _ _ _) ho _ _

theorem charged (all : ∀ i, i ∈ vs) (ds pts : List V) (caps : List P)
    (fee : Op V → Nat) {other : Lanes P} (ho : ordered other) (ha : Feasible g A) :
    let d := build g A vs ds pts caps fee other
    let r := measured d
    let paid := due (rows d).flatten r.1
    Best (Fires g (· ∈ caps) (runAll A d.ops)) r.1 ∧
    ParityInvoiceCore.Doubles paid 1 (r.2.map (bill fee)) ∧
    (r.2.map (bill fee)).sum ≤ 1+4*paid ∧ 2^r.2.length ≤ max 2 (4*paid) ∧
    Short (positions (rows d)) r.2 := by
  intro d r _
  obtain ⟨e,sh⟩ := exact_eval g A vs ds pts caps fee ho
  have h := correct all ds pts caps (rows d).flatten ha
  rw [← e] at h
  simp only [List.length_map] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,sh⟩

def voucher (all : ∀ i, i ∈ vs) (ds pts : List V) (caps : List P)
    (fee : Op V → Nat) {other : Lanes P} (ho : ordered other) (ha : Feasible g A) :
    ParityInvoiceCore.Run :=
  let d := build g A vs ds pts caps fee other
  let r := measured d
  ⟨due (rows d).flatten r.1, r.2.map (bill fee),
   (charged all ds pts caps fee ho ha).2.1⟩

theorem committed {ds pts : List V} (all : ∀ i, i ∈ vs) (caps : List P)
    (fee : Op V → Nat) {other : Lanes P} (ho : ordered other)
    {L : Type} (p : Paths g L) (ha : Feasible g A) (hc : Closed g A)
    (hb : ∀ d ∈ ds, ∀ f ∈ ds, g.block d = g.block f → d = f)
    (pos : ∀ c ∈ caps, 0 < c) {δ : P}
    (out : (measured (build g A vs ds pts caps fee other)).1 = some (δ+δ)) :
    let d := build g A vs ds pts caps fee other
    let C := trial g.h (δ+δ) A d.ops
    Trace g.h (Strong g) A d.ops ∧ First g (· ∈ caps) C (δ+δ) ∧
    Feasible (advance g δ) C ∧
    (∀ gs, Rediscovery g ds pts δ C gs →
       Closed (advance g δ) (runAll C gs) → δ+δ ∈ caps) := by
  let d := build g A vs ds pts caps fee other
  apply commit all caps (rows d).flatten p ha hc hb pos
  rw [← (exact_eval g A vs ds pts caps fee ho).1]
  exact out

#print axioms sorted_rows
#print axioms record_price
#print axioms same_probe
#print axioms refinement
#print axioms exact_eval
#print axioms charged
#print axioms committed
end ParityLocalMeter
