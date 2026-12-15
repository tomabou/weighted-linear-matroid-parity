import WordRollDigits
import WordPriceReach
namespace WordRoll
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
variable {ls : List Nat} {f g : Nat→Int} {X Y : Lex P} {L : Nat→Nat→Int} {W B : Nat}

def sign (H : Harvest F P) (u : Input F P) (i : Nat) : Int :=
  if i<span u then if turns H i then -1 else 1 else 1

def side (H : Harvest F P) (u : Input F P) (i : Nat) : Int :=
  if i<span u then 0 else if inside H u i then 1 else -1

def moved (H : Harvest F P) (u : Input F P) (L : Nat→Nat→Int) (i j : Nat) :=
  sign H u i * L (previous H u i) j + side H u i * (2*H.shiftDigits (face H u i) j)

theorem flip (a : Tagged sc ls X f) : Tagged sc ls (-X) (fun j=> -f j) := by
  have t:=WordRelative.negative a
  rw [show -(X+X)= -X+ -X by grind] at t
  exact t

theorem deltaTag (a : H.Restart sc u routes) (mk : k∈H.board.cs) :
    Tagged sc (List.range (grand u)) (Reopen.Gauge.Word.delta H k)
      (fun j=>2*H.shiftDigits k j) := by
  have x:=(Reopen.Gauge.Word.shift a.contact mk).2
  have z := joined x x
  rw [show (fun j=>H.shiftDigits k j+H.shiftDigits k j)=(fun j=>2*H.shiftDigits k j) by funext j;omega] at z
  exact z

theorem rollover (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (mi : i<span u+2*(reserve x.harvest.board).cs.length) :
    Tagged sc (List.range (grand u)) ((accounts x.harvest u).p i) (moved x.harvest u L i) ∧
    ∀j<grand u,(moved x.harvest u L i j).natAbs≤16 := by
  have key := priorAxis a mi
  have base := raw.tag _ key
  have bound := fun j mj=>tiny en a raw key (j:=j) mj
  rw [accounts,renewal a mi,shiftedP]
  unfold moved
  by_cases real : i<span u
  · simp only [sign,side,real,ite_true,Int.zero_mul,Int.add_zero]
    cases g:turns x.harvest i
    · simp only [Bool.false_eq_true,ite_false,Int.one_mul]
      exact ⟨base,fun j mj=>Nat.le_trans (bound j mj) (by decide)⟩
    simp only [ite_true,Int.neg_mul,Int.one_mul]
    exact ⟨flip base,fun j mj=>by have :=bound j mj;omega⟩
  have mk := back a (j:=index u i) (by unfold index;omega)
  have move:=deltaTag a mk
  have sz:=(Reopen.Gauge.Word.shift a.contact mk).1
  simp only [sign,side,real,ite_false,Int.one_mul,face]
  cases g:inside x.harvest u i
  · simp only [Bool.false_eq_true,ite_false,Int.neg_mul,Int.one_mul]
    refine ⟨?_,fun j mj=>by have:=bound j mj;have:=sz j;omega⟩
    rw [show ∀A B:Lex P,A-B=A+ -B by intros;grind]
    exact plus base (flip move)
  simp only [ite_true,Int.one_mul]
  exact ⟨plus base move,fun j mj=>by have:=bound j mj;have:=sz j;omega⟩

theorem reprice (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (raw : Raw sc u (contactAt c).x.harvest L) :
    Raw sc u (after c).harvest (moved (contactAt c).x.harvest u L) := by
  have a := (cycle c).1.restart
  have ok := re.authorized.1
  have len := (Compact.Indexed.station ok.state.mounted.st ok.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at len
  have size : (after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length := List.length_map _
  have val (i : Nat) (mi : i∈axes (after c)) := rollover en a raw (i:=i) (by
    have t := WordOrbit.Packed.bound (renew c) ok mi
    unfold axes at t;omega)
  exact ⟨fun i mi=>(val i mi).1,fun i mi=>(val i mi).2⟩

theorem mainBound (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (member : e∈(schedule c).rows)
    (part : ls.Sublist (tags e.2)) :
    (mainAxis sc).Small (grand u*(maxPrice u W+maxPrice u W))
      (price (due (contactAt c).x.harvest) ls) := by
  have good := (WordSize.localBound en.big en.even en.legal input en.reached).1
  have a:= (cycle c).1.restart
  have perm:=(total re).2.2.2 e member
  have lim : ls.length ≤ grand u :=
    Nat.le_trans part.length_le (by rw [perm.2.1.length_eq];unfold bits
                                    exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq List.length_range))
  apply WordSize.Axis.Small.mono _ (Nat.mul_le_mul_right _ lim)
  apply WordSize.Axis.Small.total
  intro i mi
  have sz:=List.mem_range.mp (List.mem_filter.mp (perm.2.1.subset (part.subset mi))).1
  have src (j : Nat) (hj : j<span u) := by
    have p:=priorAxis a (i:=j) (by omega)
    rw [onReal a hj] at p
    exact good.raw j p
  have := PortController.totalColumns u en.even
  exact (src (2*i) (by omega)).add (src (2*i+1) (by omega))

#print axioms mainBound
#print axioms reprice
end WordRoll
