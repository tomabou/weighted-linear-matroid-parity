import PortZeroSearch

/-! One exact opposite-height lookup from receiver pointer register 42 in
the resident height bank rooted at register 41. Work is independently
bounded by tree depth. An empty result is not a comparison oracle. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

structure Thin (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<61 ∨ 63<i ∧ i<89 ∨ 94<i → y.index i=x.index i
  val : ∀ i, 10≤i → y.value i=x.value i
  mem : y.field=x.field
  res : y.result=x.result

theorem high (h : Resident n b x.index t r) (p : i∈items t) : 100≤i := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil p)
  | node _ _ hi _ _ _ _ _ _ _ _ il ir =>
    rcases List.mem_append.mp p with l|rest
    · exact il l
    rcases List.mem_cons.mp rest with rfl|r
    · exact hi
    exact ir r

def setup : List Atom := [.mov 62 42,.lit 90 0,.mov 91 41,.lit 92 0]
def lookup := block setup ;;ₚ (block PortIndexBounds.init ;;ₚ block PortIndexBounds.lower) ;;ₚ search

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}

theorem matchHeight (bank : Resident n b x.index t (x.index 41))
    (input : 100≤x.index 42) (sorted : Ordered (key x) t) :
    ∃ y, Runs sc u lookup x y (25*depth t+10) ∧ Thin x y ∧
      Exact (key x) (-key x (x.index 42)) t (y.index 92) ∧ y.index 90=0 := by
  let v := after sc x setup
  have v62 : v.index 62=x.index 42 := rfl
  have a : v.index 90=0 := rfl
  have d : v.index 91=x.index 41 := rfl
  have e : v.index 92=0 := rfl
  have stay : ∀ i, i<61 ∨ 63<i ∧ i<89 ∨ 94<i → v.index i=x.index i := by
    intro i range
    have h62 : i≠62 := by omega
    have h90 : i≠90 := by omega
    have h91 : i≠91 := by omega
    have h92 : i≠92 := by omega
    simp only [v,setup,after,act,setI,put,h62,h90,h91,h92,↓reduceIte]
  obtain ⟨w,fee,lim,g,val,mem,res⟩ :=
    PortIndexBounds.lowerRun (sc:=sc) (u:=u) (x:=v) (by rwa [v62])
  have same (i : Nat) (h : i<61 ∨ 63<i ∧ i<89 ∨ 94<i) : w.index i=x.index i :=
    (g i (by omega)).trans (stay i h)
  have check : ∀ i∈items t,key w i=key x i := by
    intro i p
    have := high bank p
    unfold key
    rw [val i (by omega) (by omega) (by omega),val (i+1) (by omega) (by omega) (by omega)]
    rfl
  have live := bank.transport (c:=w.index) (fun _ lo _=>same _ (by omega))
  have tgt : limit w= -key x (x.index 42) := lim
  obtain ⟨z,c,f,out⟩ := seek (sc:=sc) (u:=u) live
    ((g _ (by decide)).trans d) ((g _ (by decide)).trans a) ((g _ (by decide)).trans e)
    tgt check sorted
  refine ⟨z,((straight sc u x setup).seq (fee.seq c)).mono ?_,
    ⟨fun _ h=>(f.keep _ h).trans (same _ h),?_,f.mem.trans mem,f.res.trans res⟩,
    out,f.test.trans ((g _ (by decide)).trans a)⟩
  · simp only [setup,List.length_cons,List.length_nil];omega
  intro i lo
  rw [f.val,val i (by omega) (by omega) (by omega)]
  rfl

#print axioms matchHeight
end PortZero
