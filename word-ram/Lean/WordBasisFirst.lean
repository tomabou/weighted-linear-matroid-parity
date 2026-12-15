import WordBasisSweep
import WordBootBasis
import WordThreadRoster
namespace WordRAM.Native.Birth
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before)
open WordRAM.Native.Dynamic (text)
open WordBootAuxCPU (atPC)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l B : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

open WordAudit (blockWidth blockCount)
open WordRelative.Source (boot seed Good initialSheet)
open Low32 (InputAt)
open Low32.Seed.Gate.Serial (Retained)
open Consult.Roster (Slot)
variable {T : TensorBlocks.Table} {W : Nat}

def shift (n : Nat) := blockCount n*blockWidth n+1

theorem budget (n : Nat) (pos : 1≤n) :
    22+2*n*rate (blockCount n) (blockWidth n) (shift n) n≤13000*(n*n*blockWidth n) := by
  let r := blockCount n
  let w := blockWidth n
  have ⟨lo,le,_,sq⟩ := WordAudit.blockDims pos
  have ss : r*w≤4*n := le_trans (Nat.mul_le_mul_right _ le) sq
  have sz : w≤4*n := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have rows : shift n+n+2*n ≤ 8*n := by unfold shift; unfold r w at *;omega
  have cost : layerCost w (shift n+n+2*n) 7+3≤3800*n := by
    unfold layerCost digitFee offFee entryFee diagFee quadCost
    omega
  have work : r*(layerCost w (shift n+n+2*n) 7+3)≤3800*(n*w) :=
    Nat.le_trans (Nat.mul_le_mul le cost) (by apply Nat.le_of_eq;ring)
  have nw : n≤n*w := Nat.le_mul_of_pos_right _ lo
  have lim : rate r w (shift n) n≤6100*(n*w) := by
    unfold rate Dynamic.fee Linear.primFee insertCost
    omega
  have t : 2*n*rate r w (shift n) n ≤12200*(n*n*w) :=
    Nat.le_trans (Nat.mul_le_mul_left _ lim) (by apply Nat.le_of_eq;ring)
  have hi : 1≤n*n*w := Nat.mul_pos (Nat.mul_pos pos pos) lo
  change 22+2*n*rate r w (shift n) n≤13000*(n*n*w)
  omega

def First (ok : Good T sc u (boot T sc u)) (L : Nat→Int) (K : Nat) (D : File b) :=
  InputAt sc (grand u) (seed ok).x D.main (fun i=>i+1) (span u+1) 0 ∧
  Retained T sc u (seed ok).x D.main ∧
  ∃ (J : Job F P) (y : Ctrl F P) (prog : PortChart.Cmd) (M : Nat→Int) (V : Store),
    J.sc=sc ∧ J.u=u ∧ initialSheet T J.sc J.u y=(seed ok).x ∧ PortWeighted.Started T prog J y ∧
    Built J L D (blockCount (grand u)) (blockWidth (grand u)) (shift (grand u)) K (span u) M V ∧
    ∀ i∈(seed ok).x.line.desk.shelf.axes,
      WordRelative.Tagged sc (List.range (grand u)) ((seed ok).x.book.p i) (result J i) ∧
      Slot sc M V (desc (blockWidth (grand u)) (grand u)) (shift (grand u)+grand u+span u)
        (shift (grand u)+grand u+i) ((seed ok).x.book.p i) (result J i)

theorem full (front tail : List Code) (pc : Small b (front.length+47))
    (ok : Good T sc u (boot T sc u)) (base : WordBootBasis.Ready ok L K H)
    (correct : weightsOK u sc L) (bounded : ∀j<u.g,(L j).natAbs≤W)
    (cap : 3*(2*(u.g*W)+2)≤K) (room : Small b (9*grand u)) (space : Small b 66)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1) :
    ∃ D q,Run C I (front++execute front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+48))) q ∧ q≤13000*(grand u*grand u*blockWidth (grand u)) ∧
      First ok L K D ∧ D.main .gram=H.main .gram := by
  obtain ⟨low,rich,A,init⟩ := base
  obtain ⟨J,y,prog,rfl,rfl,same,fresh,md⟩ := rich
  have big := J.start.large
  have pos : 2≤grand J.u := by unfold grand;omega
  have gpos : 0<J.u.g := by have h := J.legal.2.1;unfold Input.n at h;omega
  have good := (Launch.weightBound bounded (safe.slot.down (by omega)) gpos).2
  have ⟨_,le,cover,sq⟩ := WordAudit.blockDims (show 1≤grand J.u by omega)
  have size := le_trans (Nat.mul_le_mul_right _ le) sq
  obtain ⟨D,q,M,V,t,z,h,e⟩ := native (C:=C) (I:=I) (σ:=σ) front tail pc init md good cap safe
    (room.down (by omega)) space cover
  rw [←totalColumns J.u J.even] at z
  refine ⟨D,q,t,le_trans z (budget _ (by omega)),⟨WordBootBasis.low_stays ok low e,
    ⟨J,y,prog,rfl,rfl,same,fresh,preserved md e⟩,J,y,prog,M,V,rfl,rfl,same,fresh,h,?_⟩,e⟩
  intro i hi
  rw [←same] at hi ⊢
  have on := List.mem_range.mp ((PortLaunch.launchedAxes fresh).2.mem_iff.mpr hi)
  have val : (initialSheet T J.sc J.u y).book.p i = PortPivot.resumeH J.u J.sc J.x J.d i := by
    change PortLaunch.read J.u y i=_
    rw [PortLaunch.readExact fresh.fresh.signed on];rfl
  rw [val]
  obtain ⟨a,b⟩ := h.rows i on
  refine ⟨atResult on,by omega,?_,?_⟩
  · unfold shift;rw [a];exact height correct on
  intro c;unfold shift;rw [b];rfl

#print axioms full
end WordRAM.Native.Birth
