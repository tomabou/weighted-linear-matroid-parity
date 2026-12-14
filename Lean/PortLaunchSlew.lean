import PortLaunchBanks

/-! Locate the two live label banks by a unary loop. The literal
constant is the table-specific header, never the dimension. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
  PortController
open TensorBlocks (Table)
open StencilPort (header)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y z : Ctrl F P} {i j : Nat}

set_option maxHeartbeats 1800000

def anchorOps (t : Table) : List Atom :=
  [.mov 11 (header t),.lit 18 (header t+16),.lit 26 0]
def strideOps : List Atom := [.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,
  .inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 26]
def slew (t : Table) := block (anchorOps t) ;;ₚ loop (.le 11 26) (block strideOps)
def loadOps : List Atom := [.lit 20 0,.lit 21 1,.lit 22 0,.lit 23 0]
def point (t : Table) :=
  slew t ;;ₚ advance 18 13 ;;ₚ block [.mov 19 18] ;;ₚ advance 19 11 ;;ₚ block loadOps
def paint (t : Table) := point t ;;ₚ banks

structure Slew (t : Table) (D : Job F P) (x : Ctrl F P) (i : Nat) (y : Ctrl F P) : Prop where
  still : Still x y
  N : y.index 11 = D.N
  m : y.index 12 = D.u.m
  ordinary : y.index 13 = count D.u
  line : y.index 14 = D.d.line
  top : y.index 15 = D.d.top
  mate : y.index 16 = D.d.mate
  row : y.index 18 = header t+16+12*i
  slot : y.index 26 = i

theorem Decoded.slew (e : Decoded t D x) :
    ∃ y, Runs D.sc D.u (PortLaunch.slew t) x y (15*D.N+4) ∧ Slew t D x D.N y := by
  have start : Slew t D x 0 (after D.sc x (anchorOps t)) := by
    refine ⟨?_,e.fresh.live.dim,e.rows,e.bound,congrArg Bid.line e.winner,
      congrArg Bid.top e.winner,congrArg Bid.mate e.winner,rfl,rfl⟩
    repeat' apply Still.set (lo:=by decide) (hi:=by decide)
    exact Still.refl _
  have next (i : Nat) (h : i < D.N) (y : Ctrl F P) (a : Slew t D x i y) :
      ¬test y (.le 11 26) ∧ ∃ z, Runs D.sc D.u (block strideOps) y z 13 ∧ Slew t D x (i+1) z := by
    refine ⟨by rw [test,a.N,a.slot];omega,_,straight _ _ _ strideOps,?_,a.N,
      a.m,a.ordinary,a.line,a.top,a.mate,?_,congrArg Nat.succ a.slot⟩
    · repeat' apply Still.set (lo:=by decide) (hi:=by decide)
      exact a.still
    change y.index 18+12=_
    rw [a.row];omega
  obtain ⟨y,q,a⟩ := iterate (Slew t D x) start next (fun z p => by rw [test,p.N,p.slot];omega)
  exact ⟨_,((straight _ _ _ (anchorOps t)).seq q).mono (by
    change 3+(D.N*(13+2)+1) ≤ _
    omega),a⟩

theorem Decoded.point (e : Decoded t D x) :
    ∃ y, Runs D.sc D.u (PortLaunch.point t) x y (1220*D.u.n+13) ∧ Ink t D x 0 0 y := by
  obtain ⟨z,f,a⟩ := e.slew
  have r := advanceRun (i:=18) (j:=13) D.sc D.u z (by decide) (by decide) (by decide)
  rw [a.ordinary] at r
  let k := raised z 18 (count D.u)
  have moved : k.index 18 = queueBase t D.u := by
    change z.index 18 + count D.u = _
    rw [a.row,queueBase,flags,archive,Job.N]
    omega
  have g := straight D.sc D.u k [.mov 19 18]
  let l := setI k 19 (k.index 18)
  have s := advanceRun (i:=19) (j:=11) D.sc D.u l (by decide) (by decide) (by decide)
  rw [show l.index 11=D.N from a.N] at s
  let y := after D.sc (raised l 19 D.N) loadOps
  have same : Still x y := by
    unfold y loadOps
    repeat' apply Still.set (lo:=by decide) (hi:=by decide)
    exact a.still
  refine ⟨y,(f.seq (r.seq (g.seq (s.seq (straight _ _ _ loadOps))))).mono ?_,
      same.window _ _,fun _ h => False.elim (by omega),a.N,a.m,a.ordinary,
      a.line,a.top,a.mate,moved,?_,rfl,rfl,rfl,rfl⟩
  · change 15*D.N+4 + (4*count D.u+2 + (1 + (4*D.N+2+4))) ≤ _
    have := D.cap
    unfold Job.N;omega
  change k.index 18+D.N=_
  rw [moved];rfl

#print axioms Decoded.slew
#print axioms Decoded.point

end PortLaunch
