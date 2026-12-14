import PortChartChargeFork

/-! Issue a genuinely fresh zero-charge cut. Older signed costs, cut separation and depth are unaffected. The active bud roster retains precisely the bare old entries. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout)
open ParityProgressWitness (height)
open ParityShieldPort (depth)
variable {a : Desk F P} {S : Nat → Nat → Bool} {cs buds : List Nat} {q p : Nat → Lex P}
    {U : Nat → Bool} {B N D E : List Nat}

def widen (S : Nat → Nat → Bool) (k : Nat) (U : Nat → Bool) (l : Nat) :=
  if l=k then U else S l

def credit (q : Nat → Lex P) (k l : Nat) : Lex P :=
  if l=k then 0 else q l

def visible (U : Nat → Bool) (buds : List Nat) := buds.filter (fun i=> !U i)

omit [LE P] [DecidableLE P] in
theorem extendMetrics (free : k∉cs) (U : Nat → Bool) (i j : Nat) :
    sep (widen S k U) (credit q k) cs i j=sep S q cs i j ∧
    depth (widen S k U) (credit q k) cs i=depth S q cs i := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons l ls ih =>
    have ne : l≠k := fun e=>free (by rw [e]; exact List.mem_cons_self)
    have ⟨a,b⟩ := ih (fun m=>free (List.mem_cons_of_mem _ m))
    rw [sep,sep,depth,depth,a,b,widen,credit,ite_eq_right ne,ite_eq_right ne]
    exact ⟨rfl,rfl⟩

omit [LE P] [DecidableLE P] in
theorem newMetrics (free : k∉cs) (U : Nat → Bool) (i j : Nat) :
    sep (widen S k U) (credit q k) (k::cs) i j=sep S q cs i j ∧
    height (widen S k U) (k::cs) p (credit q k) i=height S cs p q i := by
  have ⟨a,b⟩ := extendMetrics (q:=q) (S:=S) free U i j
  rw [ParityProgressWitness.height,ParityProgressWitness.height,sep,depth,a,b,credit,ite_eq_left rfl]
  simp only [ite_self];grind

omit [Field F] [DecidableEq F] in
theorem Charges.widened (h : Charges sc u B N D E S q cs p) (free : k∉cs) (U : Nat → Bool)
    [Std.IsLinearOrder P] :
    Charges sc u B N D E (widen S k U) (credit q k) (k::cs) p := by
  have key (l : Nat) (m : l∈k::cs) (pos : 0<credit q k l) :
      l∈cs ∧ 0<q l ∧ widen S k U l=S l := by
    have ne : l≠k := by
      intro e
      rw [credit,ite_eq_left e] at pos
      exact pos.2 (Std.le_refl _)
    rw [credit,ite_eq_right ne] at pos
    exact ⟨(List.mem_cons.mp m).resolve_left ne,pos,ite_eq_right ne⟩
  refine ⟨h.pairs,?_,?_,?_⟩
  · intro l m pos
    obtain ⟨old,gt,same⟩ := key l m pos
    rw [same];exact h.same l old gt
  · intro l m pos
    obtain ⟨old,gt,same⟩ := key l m pos
    rw [same];exact h.odd l old gt
  have eq : cs.map (credit q k)=cs.map q :=
    List.map_congr_left fun i hi=>ite_eq_right (fun e : i=k=>free (e ▸ hi))
  rw [h.total]
  change price q cs=credit q k k + price (credit q k) cs
  unfold price
  rw [eq,credit,ite_eq_left rfl];grind

omit [DecidableEq F] [DecidableLE P] in
theorem widenLedger (dual : a.Ledger S q cs p buds) (free : k∉cs) (U : Nat → Bool)
    [Std.IsLinearOrder P] :
    a.Ledger (widen S k U) (credit q k) (k::cs) p (visible U buds) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i m
    rw [credit]
    split
    · exact Std.le_refl _
    next n => exact dual.nonneg i ((List.mem_cons.mp m).resolve_left n)
  · intro z m l hl
    obtain ⟨old,out⟩ := List.mem_filter.mp m
    rw [widen]
    split
    · simpa using out
    next n => exact dual.bare z old l ((List.mem_cons.mp hl).resolve_left n)
  · intro i hi
    rw [(newMetrics free U i i).2]; exact dual.prices i hi
  · intro i j nz
    rw [(newMetrics (p:=p) free U i j).1]; exact dual.dual i j nz

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Local.widened (loc : Local a S cs) (valid : ∀ i,U i=true→i∈a.shelf.axes)
    (same : ∀ i j,U i=true→U j=true→a.s.g.block i=a.s.g.block j) (k : Nat) :
    Local a (widen S k U) (k::cs) := by
  constructor
  · intro l m
    rw [widen]
    split
    · exact valid
    next n => exact loc.scope l ((List.mem_cons.mp m).resolve_left n)
  · intro l m
    rw [widen]
    split
    · exact same
    next n => exact loc.block l ((List.mem_cons.mp m).resolve_left n)

#print axioms Charges.widened
#print axioms widenLedger
end Exit
end PortChart
