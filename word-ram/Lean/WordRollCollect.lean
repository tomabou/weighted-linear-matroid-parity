import WordRollProbe
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h g : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}

variable {t l : Nat} {U : List Nat}
def cuts (H : Harvest F P) := (reserve H.board).cs.length
def subtotalAt (H : Harvest F P) (u : Input F P) (n t : Nat) : Nat→List Nat
  | 0 => []
  | k+1 => line H u (max n (k+1)) t k

def par (H : Harvest F P) (u : Input F P) (k : Nat) :=
  owner (accounts H u).sets (Reopen.tip (accounts H u) k) k

theorem sourceKey (H : Harvest F P) (u : Input F P) (t : Nat) :
    voter H u t≤cuts H := by
  unfold voter;split;exact limit _ _ _;exact Nat.zero_le _

theorem incoming (H : Harvest F P) (u : Input F P) (t q : Nat) (le : q≤cuts H) :
    subtotalAt H u (cuts H) (t+1) q= subtotalAt H u (cuts H) t q++
      (if voter H u t=q ∧ q≠0 then [t] else []) := by
  cases q with
  | zero=>simp [subtotalAt]
  | succ q=>
    simp only [subtotalAt,line,issue,voter,cuts]
    by_cases e:turns H (2*t)=true <;>simp [e,show max (reserve H.board).cs.length (q+1)=(reserve H.board).cs.length by
      unfold cuts at le;omega]

theorem outgoing (re : Reach T sc u (after c)) (lt : k<cuts (contactAt c).x.harvest)
    (q : Nat) :
    let H:=(contactAt c).x.harvest
    let now:=subtotalAt H u (k+1) (grand u)
    (now q ++ (if par H u k=q ∧ q≠0 then now (k+1) else [])).Perm
      (subtotalAt H u k (grand u) q) := by
  let H:=(contactAt c).x.harvest
  have sz : (after c).book.cs.length=cuts H := List.length_map _
  have kp : par H u k ≤ k := limit _ _ _
  dsimp only
  cases q with
  | zero=>simp [subtotalAt]
  | succ j=>
    by_cases low : j<k
    · simp only [subtotalAt,max_eq_left (show j+1≤k+1 by omega),max_self,
        max_eq_left (show j+1≤k by omega),show (j+1≠0)↔True from iff_true_intro (by omega),and_true]
      exact step re (by rw [sz];exact lt) low
    have ne : par (contactAt c).x.harvest u k≠j+1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt kp (by omega))
    simp [ne,subtotalAt,max_eq_right (show k+1≤j+1 by omega),max_eq_right (show k≤j+1 by omega)]

theorem complete (a : H.Restart sc u routes) (k : Nat) :
    subtotalAt H u 0 (grand u) (k+1)=bits H u k := by
  simp only [subtotalAt,Nat.zero_le,max_eq_right];exact sample a k

theorem amount (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u x.harvest L)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K)
    (cover : Covers dec (grand u)) (le : t≤grand u) (small : q≤cuts x.harvest)
    (same : U.Perm (subtotalAt x.harvest u n t q)) :
    (mainAxis sc).Small K (price (due x.harvest) U) ∧
      ∀d,(embed dec (subtotal L U) d).natAbs ≤ 16 := by
  cases q with
  | zero =>
    rw [subtotalAt,List.perm_nil] at same
    subst U
    rw [price,List.map_nil,List.sum_nil]
    refine ⟨WordSize.Axis.empty _ _,?_⟩
    intro d;unfold embed;cases dec d <;>simp [subtotal]
  | succ k =>
    rw [subtotalAt] at same
    have mk : k<(reserve x.harvest.board).cs.length:=small
    obtain ⟨nod,sub⟩:=covered (n:=max n (k+1)) (k:=k) a le
    have inc : U⊆bits x.harvest u k := fun _ m=>sub (same.subset m)
    have nd := same.nodup_iff.mpr nod
    constructor
    · have good := (WordSize.localBound en.big en.even en.legal input en.reached).1
      have len : U.length≤grand u := by
        have z := ParityDefect.subset_bound nd (B:=List.range (grand u))
          (fun _ m=>(List.mem_filter.mp (inc m)).1)
        rw [List.length_range] at z;exact z
      apply WordSize.Axis.Small.mono _ (Nat.le_trans (Nat.mul_le_mul_right _ len) room)
      apply WordSize.Axis.Small.total
      intro i mi
      have sz:=List.mem_range.mp (List.mem_filter.mp (inc mi)).1
      have src (j : Nat) (hj : j<span u) := by
        have p:=priorAxis a (i:=j) (by omega)
        rw [onReal a hj] at p
        exact good.raw j p
      have := PortController.totalColumns u en.even
      exact (src (2*i) (by omega)).add (src (2*i+1) (by omega))
    intro d;unfold embed
    cases val : dec d with
    | none=>exact Nat.zero_le _
    | some i =>
      change (subtotal L U i).natAbs≤16
      rw [partialCost en a raw mk nd inc (cover _ _ val)]
      have := (Reopen.Gauge.Word.shift a.contact (back a mk)).1 i
      split <;>omega

theorem finishValue (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (mk : k<cuts x.harvest) (mj : j<grand u) :
    subtotal L (bits x.harvest u k) j=deltaCode x.harvest k j := by
  rw [partialCost (ls:=bits x.harvest u k) en a raw mk (List.filter_sublist.nodup List.nodup_range) (fun _ mi=>mi) mj]
  unfold deltaCode
  by_cases e : 2*j∈x.harvest.cutReal (old x.harvest k) <;> simp [bits,mj,Harvest.shiftDigits,e]

#print axioms amount
end WordRoll.Buckets
