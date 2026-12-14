import FiveScanIndex

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Four shared indices by side and target role. Each sender takes two
height range cuts per role. The remaining block exclusion uses the
cached common-block test at each node. The resulting tournament has
exactly the reference stream order, including ties.
-/
namespace FiveScanFast
open FiveScanTree

theorem convert {A S T : Type} (le : A → A → Bool)
    {f : S → Option (A × S)} {g : T → Option (A × T)}
    {m : S → List A} {q : T → List A} (cf : Cursor f m) (cg : Cursor g q)
    (d : Nat) {xs : List S} {ys : List T} (eq : xs.map m = ys.map q) :
    model le m (build le f d xs) = model le q (build le g d ys) := by
  induction d generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp only [List.map_nil,List.map_cons,List.cons.injEq] at eq
    · rfl
    · contradiction
    · contradiction
    · exact (cf _).trans (eq.1.trans (cg _).symm)
  | succ d ih =>
    have len : xs.length = ys.length := by simpa using congrArg List.length eq
    simp only [build,join,model,len]
    rw [ih (xs:=xs.take (ys.length/2)) (ys:=ys.take (ys.length/2))
      (by rw [List.map_take,List.map_take,eq])]
    rw [ih (xs:=xs.drop (ys.length/2)) (ys:=ys.drop (ys.length/2))
      (by rw [List.map_drop,List.map_drop,eq])]

open Lean.Grind ParityGuard FiveScan
open FiveScanIndex (Index Good items remaining)
variable {V K P F : Type} (a : Task V K P F)

def height := a.xs.length.log2+1
abbrev Stock := Index a.g.block (height a)
abbrev Lane := V × Stock a

variable [DecidableEq K]
def series (s : Lane a) :=
  (remaining a.g.block (a.g.block s.1) s.2.t).map (s.1,·)

def step (s : Lane a) :=
  (FiveScanIndex.pop a.g.block (a.g.block s.1) s.2).map fun p => ((s.1,p.1),(s.1,p.2))

theorem cursor : Cursor (step a) (series a) := by
  rintro ⟨x,d⟩
  have e := FiveScanIndex.recover a.g.block (a.g.block x) d
  unfold step
  dsimp only
  cases h : FiveScanIndex.pop a.g.block (a.g.block x) d with
  | none =>
    rw [h] at e
    change [] = (remaining a.g.block (a.g.block x) d.t).map (x,·)
    rw [←e]; rfl
  | some p =>
    rw [h] at e
    change (x,p.1) :: (remaining a.g.block (a.g.block x) p.2.t).map (x,·) =
      (remaining a.g.block (a.g.block x) d.t).map (x,·)
    rw [←e]; rfl

variable [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

def axis (r s : Bool) := (FiveScan.group a r).filter (fun y =>
  decide (a.g.pos y = s ∧ (a.g.role y = .plus ∨ a.g.role y = .idle)))

omit [DecidableEq K] [IntModule P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] in
theorem size (r s : Bool) : (axis a r s).length < 2^(height a) := by
  apply Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _))
  rw [sortedAxis,List.length_mergeSort]
  exact Nat.lt_log2_self

def bank (r s : Bool) : Stock a :=
  let h := FiveScanIndex.built a.g.block (height a) (axis a r s) (size a r s)
  ⟨FiveScanIndex.build a.g.block (height a) (axis a r s),h.1,h.2.2⟩

omit [IntModule P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem contents (r s : Bool) : items (bank a r s).t = axis a r s :=
  (FiveScanIndex.built a.g.block (height a) (axis a r s) (size a r s)).2.1

def Sorted (d : Stock a) :=
  (items d.t).Pairwise (fun x y => a.g.h x ≤ a.g.h y)

omit [IntModule P] [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem arranged (r s : Bool) : Sorted a (bank a r s) := by
  rw [Sorted,contents]
  have ht : ∀ e f g, heightLe a e f = true → heightLe a f g = true →
      heightLe a e g = true := by simp only [heightLe,decide_eq_true_eq]; intros; grind
  have hh : ∀ e f, (heightLe a e f || heightLe a f e) = true := by
    simp only [heightLe,Bool.or_eq_true,decide_eq_true_eq]
    intros; grind
  apply List.Pairwise.filter
  apply List.Pairwise.filter
  exact (List.pairwise_mergeSort ht hh a.xs).imp (fun h => _root_.of_decide_eq_true h)

def lower (x y : V) := decide (¬ a.g.h x + a.g.h y ≤ 0)
def upper (x : V) (r : Bool) (y : V) :=
  let s := a.g.h x + a.g.h y
  below a (if r then s else s+s)

def cut (x : V) (r : Bool) (d : Stock a) : FiveScanIndex.Tree V K :=
  FiveScanIndex.upper a.g.block (upper a x r) (FiveScanIndex.lower a.g.block (lower a x) d.t)

theorem trimmed (x : V) (r : Bool) (d : Stock a) (ok : Sorted a d) :
    Good a.g.block (cut a x r d) ∧
    items (cut a x r d) = ((items d.t).filter (lower a x)).filter (upper a x r) ∧
    FiveScanIndex.depth (cut a x r d) ≤ height a := by
  have lo := FiveScanIndex.low a.g.block (lower a x) d.good
    (ok.imp (by intro y z le; simp only [lower,decide_eq_true_eq]; grind))
  have hi := FiveScanIndex.high a.g.block (upper a x r) lo.1 (by
    rw [lo.2.1]
    apply List.Pairwise.filter
    apply ok.imp
    intro y z le
    simp only [upper,below]
    cases a.cap <;> cases r <;> simp <;> grind)
  exact ⟨hi.1,hi.2.1.trans (by rw [lo.2.1]),Nat.le_trans hi.2.2 (Nat.le_trans lo.2.2 d.bound)⟩

def start (x : V) (r : Bool) (d : Stock a) (ok : Sorted a d) : Lane a :=
  if a.g.role x = .plus then
    let h := trimmed a x r d ok
    (x,⟨cut a x r d,h.1,h.2.2⟩)
  else (x,⟨.nil,trivial,Nat.zero_le _⟩)


theorem seed (x : V) (r : Bool) :
    series a (start a x r (bank a r (!a.g.pos x)) (arranged a r (!a.g.pos x))) =
    stream a (x,group a r) := by
  by_cases h : a.g.role x = .plus
  · simp only [start,if_pos h,series,remaining,(trimmed a x r _ (arranged a r _)).2.1,
      contents,stream,List.filter_map]
    apply congrArg (List.map (x,·))
    simp only [axis,List.filter_filter]
    apply List.filter_congr
    intro y m
    have hv : high a y = r := beq_iff_eq.mp (List.mem_filter.mp m).2
    have ph : a.g.role y = .plus ↔ r = true := by rw [←hv]; simp [high]
    simp only [lower,upper,Function.comp_apply,FiveScan.eligible,due,deadline,h]
    cases r <;> cases a.g.pos x <;> cases a.g.pos y <;> simp_all <;> grind
  · simp [start,h,series,remaining,items,stream,List.filter_map,List.filter_eq_nil_iff,FiveScan.eligible]

def starts :=
  let pt := bank a true true
  let pf := bank a true false
  let it := bank a false true
  let iff' := bank a false false
  a.xs.flatMap fun x =>
    if a.g.pos x then
      [start a x true pf (arranged a true false),start a x false iff' (arranged a false false)]
    else
      [start a x true pt (arranged a true true),start a x false it (arranged a false true)]

theorem sameLists : (starts a).map (series a) = (lanes a).map (stream a) := by
  simp only [starts,lanes,List.map_flatMap]
  apply congrArg (fun f => List.flatMap f a.xs)
  funext x
  have yes := seed a x true
  have no := seed a x false
  cases e : a.g.pos x <;> simp [e] at yes no ⊢ <;> exact ⟨yes,no⟩

def eventTree := build (earlier a) (step a) (levels a) (starts a)

theorem sameOrder : model (earlier a) (series a) (eventTree a) = order a :=
  convert _ (cursor a) (FiveScan.cursor a) _ (sameLists a)

variable [Field F] [DecidableEq F]

def run := walk a (step a) (a.xs.length*a.xs.length) (eventTree a)

theorem agree : (run a).1 = FiveScan.run a ∧
    (run a).2 ≤ (levels a+1) * (FiveScan.run a).misses.length := by
  have g := built (earlier a) (step a) (series a) (levels a) (starts a)
  have len : (model (earlier a) (series a) (eventTree a)).length ≤ a.xs.length*a.xs.length := by
    rw [sameOrder,(order_perm a).length_eq,←extent a.xs a.xs]
    exact List.length_filter_le _ _
  have s := simulates a (step a) (series a) (cursor a) _ (eventTree a) g.1 len
  have d : depth (eventTree a) = levels a := g.2
  rw [sameOrder,←(verified a).1,d] at s
  exact ⟨s.1,by unfold run; rw [←s.1]; exact s.2⟩

#print axioms convert
#print axioms cursor
#print axioms size
#print axioms contents
#print axioms arranged
#print axioms trimmed
#print axioms seed
#print axioms sameLists
#print axioms sameOrder
#print axioms agree
end FiveScanFast
