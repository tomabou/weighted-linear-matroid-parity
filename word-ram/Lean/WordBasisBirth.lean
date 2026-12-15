import WordBasisLaunch
import WordLinearRow
namespace WordRAM.Native.Birth
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open ParityPriceDigits (count)
open WordSize Low32.Seed
open PortChart (Job) 
open Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P}
  {b f r w m i j n K s : Nat}

def scalar (J : Job F P) (L : Nat→Int) (i : Nat) : Int :=
  (Low32.Seed.sign J i-delta J i)*Launch.ext J.u L (i/2)+delta J i*Launch.ext J.u L J.d.line

def move (J : Job F P) (L : Nat→Int) (i : Nat) : Int :=
  Launch.ext J.u L (i/2)+swung J i*(Launch.ext J.u L J.d.line-Launch.ext J.u L (i/2))

theorem sub {X : Type} [IntModule X] {a : Axis X} {x y : X} {p q : Int}
    (u : a.R x p) (v : a.R y q) : a.R (x-y) (p-q) := by
  rw [show x-y=x+ -y by grind only,Int.sub_eq_add_neg]
  exact a.add u (a.neg v)

theorem stamped (input : weightsOK J.u J.sc L) :
    (mainAxis J.sc).R (PortLaunch.stamp J)
      (Launch.ext J.u L J.d.line-Launch.launch J.u L) := by
  have p : Written J.sc J.u J.x (grand J.u) := J.start.start.prices
  have q := Launch.pair input p (i:=J.d.line) (by have := J.offer.line;unfold grand;omega)
  have gap (k : Nat) (lt : k<J.u.m) :
      (mainAxis J.sc).R (PortEvent.gap J.u J.x k J.d.line)
        (Launch.ext J.u L J.d.line-Launch.launch J.u L) := by
    have d := Launch.pair input p (i:=count J.u+k) (by unfold grand;omega)
    rw [Launch.ext,ite_eq_right (by omega)] at d
    exact sub q d
  apply (mainAxis J.sc).half
  rw [PortLaunch.stamp,PortPivot.clock_eq]
  exact (mainAxis J.sc).add (gap _ J.offer.row) (gap _ J.offer.col)

theorem actual (input : weightsOK J.u J.sc L) (ok : i<span J.u) :
    (mainAxis J.sc).R (PortPivot.atPrice J.u J.x (PortLaunch.stamp J) i) (move J L i) := by
  have p : Written J.sc J.u J.x (grand J.u) := J.start.start.prices
  have first := Launch.pair input p (i:=i/2) (by have := totalColumns J.u J.even;omega)
  have stamp := stamped input
  have swap := Launch.pair input p (edge_bound J i)
  rw [Launch.ext,ite_eq_right (by unfold gate;omega)] at swap
  have step := sub stamp (sub first swap)
  rw [show Launch.ext J.u L J.d.line-Launch.launch J.u L-
      (Launch.ext J.u L (i/2)-Launch.launch J.u L)=
      Launch.ext J.u L J.d.line-Launch.ext J.u L (i/2) by omega] at step
  by_cases native : raw J i
  · have lt : i/2<count J.u := native
    simp only [PortPivot.atPrice,lt,ite_true,PortPivot.leadCost,PortPivot.trailCost,
      PortPivot.shift,move,swung,native]
    by_cases active : PortPivot.started J.u J.x (PortLaunch.stamp J) (i/2)
    · rw [ite_eq_left active,ite_eq_left active]
      split
      · rw [Int.one_mul];exact (mainAxis J.sc).add first step
      rw [show ∀z y : Int,z+ -1*y=z-y by intro z y;omega]
      exact sub first step
    rw [ite_eq_right active,ite_eq_right active,Int.zero_mul,Int.add_zero]
    split <;> simpa only [show PortEvent.pairPrice J.x (i/2)+0=PortEvent.pairPrice J.x (i/2) by grind only,
      show PortEvent.pairPrice J.x (i/2)-0=PortEvent.pairPrice J.x (i/2) by grind only] using first
  have lt : ¬i/2<count J.u := native
  have eq : Launch.ext J.u L (i/2)=Launch.launch J.u L := ite_eq_right lt
  simp only [PortPivot.atPrice,lt,ite_false,move,swung,native]
  split
  · rw [Int.one_mul,eq]
    rw [eq] at first
    exact (mainAxis J.sc).add first stamp
  rw [show ∀z y : Int,z+ -1*y=z-y by intro z y;omega,eq]
  rw [eq] at first
  exact sub first stamp

theorem height (input : weightsOK J.u J.sc L) (ok : i<span J.u) :
    (mainAxis J.sc).R (PortPivot.resumeH J.u J.sc J.x J.d i) (scalar J L i) := by
  have e : scalar J L i=Low32.Seed.sign J i*move J L i := by unfold scalar delta move; ring
  rw [e]
  unfold Low32.Seed.sign PortPivot.resumeH
  split
  · rw [Int.neg_mul,Int.one_mul];exact (mainAxis J.sc).neg (actual input ok)
  rw [Int.one_mul];exact actual input ok


def home (J : Job F P) (i : Nat) := base J i+edge J i-2*delta J i
def away (J : Job F P) (i : Nat) := 2*delta J i
theorem total (J : Job F P) (i : Nat) : home J i=2*(Low32.Seed.sign J i-delta J i) := by
  unfold home base edge
  split <;> ring

theorem tiny (J : Job F P) (i : Nat) :
    (base J i).natAbs≤4 ∧ (edge J i).natAbs≤4 ∧
    (delta J i).natAbs≤1 ∧ (-delta J i).natAbs≤4 ∧
    (home J i).natAbs≤4 ∧ (away J i).natAbs≤2 := by
  have := small J i
  rw [total]
  unfold away
  have a : (Low32.Seed.sign J i).natAbs≤1 := by unfold Low32.Seed.sign;split <;> decide
  omega

theorem bounded (bound : ∀j,(Launch.ext J.u L j).natAbs≤K) (i : Nat) :
    (scalar J L i).natAbs≤3*K := by
  have p := bound (i/2)
  have q := bound J.d.line
  have t := tiny J i
  rw [total] at t
  have a := Int.natAbs_mul (Low32.Seed.sign J i - delta J i) (Launch.ext J.u L (i/2))
  have b := Int.natAbs_mul (delta J i) (Launch.ext J.u L J.d.line)
  have g := Nat.mul_le_mul (show (Low32.Seed.sign J i-delta J i).natAbs≤2 by omega) p
  have k := Nat.mul_le_mul t.2.2.1 q
  unfold scalar
  omega

#print axioms bounded

#print axioms height
end WordRAM.Native.Birth
