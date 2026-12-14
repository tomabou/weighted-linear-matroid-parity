import PortChartReach

/-! Stable bookkeeping region. Index slots H+8+12N+2 ... A−1 sit after all directory descriptors and before all physical field/skip-link storage. At PC263 we compute the address from N held in register 37. At termination we recompute it from the stencil header itself. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table} {d : Bid} {n : Nat}

def archive (t : Table) (n : Nat) := StencilPort.header t+8+12*(64*n)+2
def flags (t : Table) (n : Nat) := archive t n+6

theorem archiveMin (t : Table) (hn : 0<n) : 100 ≤ archive t n := by
  unfold archive
  omega

theorem archiveDir (t : Table) (n : Nat) : archive t n=
    StencilStartup.directory t n+64*n*9+2 := by
  unfold archive StencilStartup.directory
  omega

theorem Job.archived (D : Job F P) (ht : D.header=StencilPort.header t) :
    flags t D.u.n+count D.u ≤ D.base := by
  have h := D.cap
  have l : D.u.n ≤ D.E := by
    have p : D.u.n ≤ span D.u := by unfold span;omega
    exact Nat.le_trans p (Nat.le_mul_of_pos_left _ D.legal.1)
  unfold flags archive Job.base Job.N
  rw [ht]
  omega

structure Manifest (t : Table) (u : Input F P) (d : Bid) (x : Ctrl F P) : Prop where
  width : x.index (archive t u.n)=u.g
  pairs : x.index (archive t u.n+1)=count u
  line : x.index (archive t u.n+2)=d.line
  top : x.index (archive t u.n+3)=d.top
  mate : x.index (archive t u.n+4)=d.mate
  rank : x.index (archive t u.n+5)=u.m

def Tagged (t : Table) (u : Input F P) (B : List Nat) (x : Ctrl F P) :=
  ∀ j<count u, x.index (flags t u.n+j) ≠ 0 ↔ 2*j ∈ B

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem Manifest.move (h : Manifest t u d x)
    (keep : ∀ i, archive t u.n≤i → i<flags t u.n → y.index i=x.index i) :
    Manifest t u d y := by
  have e : flags t u.n=archive t u.n+6 := rfl
  exact ⟨(keep _ (by omega) (by omega)).trans h.width,
    (keep _ (by omega) (by omega)).trans h.pairs,
    (keep _ (by omega) (by omega)).trans h.line,
    (keep _ (by omega) (by omega)).trans h.top,
    (keep _ (by omega) (by omega)).trans h.mate,
    (keep _ (by omega) (by omega)).trans h.rank⟩

theorem Tagged.move {B : List Nat} (h : Tagged t u B x)
    (keep : ∀ j<count u, y.index (flags t u.n+j)=x.index (flags t u.n+j)) :
    Tagged t u B y := fun j hj=>by rw [keep j hj];exact h j hj
end

def seekScript (t : Table) (reg : Nat) : List Word :=
  [.copy 53 reg,.set 51 (StencilPort.header t+10),.set 52 12,.mul 51 53 52]
def seek (t : Table) (reg : Nat) := plan (seekScript t reg)
def seekFee (n : Nat) := 53*(64*n)+6

theorem seekRun (t : Table) (reg : Nat) (sc : Scalars P) (u : Input F P)
    (dim : x.index reg=64*n) :
    ∃ y, Runs sc u (seek t reg) x y (seekFee n) ∧ Free 51 x y ∧ y.index 51=archive t n := by
  refine ⟨_,(planRun sc u x (seekScript t reg) (by rfl)).mono ?_,
    safePlan _ (seekScript t reg) (by decide) (by rfl),?_⟩
  · change 1+(1+(1+((x.index reg*(4*12+5)+3)+0)))≤_
    rw [dim,seekFee];omega
  · change (StencilPort.header t+10)+x.index reg*12=_
    rw [dim,archive];omega

end PortChart
