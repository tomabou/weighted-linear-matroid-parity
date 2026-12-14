import PortIndexPacket

/-! Write the actual receiver and successor cursor into one fixed lane
record and publish its new deadline in the weight tape. Heap leaf and
ancestor addresses (first two index words) remain unchanged. -/
namespace PortLaneStamp
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def offsets : List Atom :=
  [.mov 94 70,.inc 94,.mov 95 94,.inc 95,.inc 95,.mov 96 95,.inc 96]
def write : List Atom :=
  [.save 95 83,.save 96 86,.subW (.reg 7) (.reg 7) (.reg 7),
   .addW (.ptr 70) (.reg 8) (.reg 7),.addW (.ptr 94) (.reg 9) (.reg 7)]
def program : Cmd := block offsets ;;ₚ block write

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Stamped (x y : Ctrl F P) (p : Nat) : Prop where
  receiver : y.index (p+3)=x.index 83
  tail : y.index (p+4)=x.index 86
  due : PortDeadlineMerge.key y p=PortIndexThreshold.limit x
  index : ∀ i, i≠p+3 → i≠p+4 → i∉[94,95,96] → y.index i=x.index i
  value : ∀ i, i≠p → i≠p+1 → i≠7 → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem run (lo : 100≤x.index 70) :
    ∃ y, Runs sc u program x y 12 ∧ Stamped x y (x.index 70) := by
  let p := x.index 70
  let a := after sc x offsets
  let y := after sc a write
  have shift1 : p+1+1+1=p+3 := by omega
  have shift2 : p+3+1=p+4 := by omega
  have a94 : a.index 94=p+1 := by simp [a,offsets,after,act,setI,put,p]
  have a95 : a.index 95=p+3 := by simp [a,offsets,after,act,setI,put,p,shift1]
  have a96 : a.index 96=p+4 := by simp [a,offsets,after,act,setI,put,p,shift1,shift2]
  have stay (i : Nat) (h : i∉[94,95,96]) : a.index i=x.index i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at h
    simp [a,offsets,after,act,setI,put, *]
  have va (i : Nat) : a.value i=x.value i := rfl
  have no (i : Nat) (k : Nat) (hi : i<100) : i≠p+k := by omega
  have nd (i : Nat) (hi : i<100) : i≠p := by omega
  have diff : p+3≠p+4 := by omega
  have diff' : p+4≠p+3 := by omega
  have priceDiff : p+1≠p := by omega
  have h93 : p≠93 := by omega
  have source : a.index 70=p := stay _ (by decide)
  have a83 := stay 83 (by decide)
  have a86 := stay 86 (by decide)
  refine ⟨y,(straight _ _ _ _).seq (straight _ _ _ _),⟨?_,?_,?_,?_,?_,rfl,rfl⟩⟩
  · change y.index (p+3)=x.index 83
    simp [y,write,after,act,setI,setV,put,a95,a96,a83,diff,
      (Ne.symm (no 96 3 (by decide))),no 86 3 (by decide),h93]
  · change y.index (p+4)=x.index 86
    simp [y,write,after,act,setI,setV,put,a95,a96,a86,diff',no 86 3 (by decide),no 96 3 (by decide)]
  · apply ParityPrice.ext <;>
      simp [PortDeadlineMerge.key,PortIndexThreshold.limit,y,write,after,act,setI,setV,put,Adr.atReg,
        a94,a95,a96,source,no 70 3 (by decide),no 70 4 (by decide),no 94 3 (by decide),no 94 4 (by decide),
        no 96 3 (by decide),no 86 3 (by decide),nd 8 (by decide),nd 9 (by decide),
        nd 7 (by decide),no 7 1 (by decide),priceDiff,va] <;> grind
  · intro i h k n
    change i≠p+3 at h
    change i≠p+4 at k
    simp [y,write,after,act,setI,setV,put,a95,a96,h,k,stay i n,no 96 3 (by decide)]
  · intro i h k m
    change i≠p at h
    change i≠p+1 at k
    simp [y,write,after,act,setI,setV,put,Adr.atReg,a94,a95,a96,source,
      no 70 3 (by decide),no 70 4 (by decide),no 94 3 (by decide),no 94 4 (by decide),
      no 96 3 (by decide),no 86 3 (by decide),h,k,m,va]

#print axioms run
end PortLaneStamp
