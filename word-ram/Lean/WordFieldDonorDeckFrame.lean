import WordFieldDonorPrepared
import WordFieldDonorLabels

/-! The companion donor decks are reusable across every numeric pivot.
Only re-installing the mask-base register is required. The immutable
ordinary cells are protected by the actual field dispatcher frame,
whether or not the pivot triggers a rebuild. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortGauge.Seek (Window)
open PortClip (Returned)
open PortChart (tape)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)

set_option maxRecDepth 8200
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {t : TensorBlocks.Table} {x y : Ctrl F P} {S : FiveStore.Store F}
  {addr mask : Nat} {is : List Nat} {d q : Nat→Nat}

/-- RawCells, but with the mask-base stored as a parameter rather than
read from a volatile register at proof time. -/
def DeckCells (x : Ctrl F P) (mask : Nat) : Nat→List Nat→Prop
  | _, [] => True
  | p, i::is => x.index p=i ∧ x.index (p+1)=mask+i ∧ DeckCells x mask (p+4) is

theorem DeckCells.use (deck : DeckCells x mask addr is) (loaded : x.index 27=mask) :
    RawCells x addr is := by
  induction is generalizing addr with
  | nil=>trivial
  | cons i is ih =>
    change x.index addr=i ∧ x.index (addr+1)=x.index 27+i ∧ RawCells x (addr+4) is
    rw [loaded]
    exact ⟨deck.1,deck.2.1,ih deck.2.2⟩

theorem rawDeck (deck : RawCells x addr is) : DeckCells x (x.index 27) addr is := by
  induction is generalizing addr with
  | nil=>trivial
  | cons i is ih => exact ⟨deck.1,deck.2.1,ih deck.2.2⟩

theorem deckFrame (keep : ∀i,addr≤i→i<addr+4*is.length→y.index i=x.index i)
    (deck : DeckCells x mask addr is) (lab : Labels x d q addr is) :
    DeckCells y mask addr is ∧ Labels y d q addr is := by
  induction is generalizing addr with
  | nil=>exact ⟨True.intro,True.intro⟩
  | cons i is ih =>
    have keep' : ∀i,addr+4≤i→i<addr+4+4*is.length→y.index i=x.index i := by
      intro j lo hi
      apply keep j (by omega)
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨deck',lab'⟩:=ih keep' deck.2.2 lab.2.2
    have p (j : Nat) (le:j<4) : y.index (addr+j)=x.index (addr+j) := by
      apply keep _ (by omega)
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    exact ⟨⟨(p 0 (by decide)).trans deck.1,(p 1 (by decide)).trans deck.2.1,deck'⟩,
      ⟨(p 2 (by decide)).trans lab.1,(p 3 (by decide)).trans lab.2.1,lab'⟩⟩

theorem deckReturned (frame : Returned t u S x y)
    (above : directory t u.n+physical u.n*9≤addr)
    (below : addr+4*is.length≤x.index (header t+1))
    (deck : DeckCells x mask addr is) (labels : Labels x d q addr is) :
    DeckCells y mask addr is ∧ Labels y d q addr is ∧
      addr+4*is.length≤y.index (header t+1) := by
  have keep : ∀i,addr≤i→i<addr+4*is.length→y.index i=x.index i := by
    intro i lo hi
    exact frame.frame.free i (by omega) (show i<x.index (header t+1) by omega)
  obtain ⟨a,b⟩:=deckFrame keep deck labels
  exact ⟨a,b,Nat.le_trans below frame.frame.base⟩

/-- The fixed workspace D+[32N,42N) sits below the first field
leaf allocation and beyond the live directory, including its counter
cells. This uses only the actual initial allocation bound and N≥64. -/
theorem roomSlab (positive : 0<u.n)
    (old : directory t u.n+(physical u.n)*(physical u.n)≤x.index (header t+1)) :
    directory t u.n+physical u.n*9≤directory t u.n+32*physical u.n ∧
    directory t u.n+42*physical u.n≤x.index (header t+1) := by
  have h : 42≤physical u.n := by unfold physical;omega
  have p := Nat.mul_le_mul_right (physical u.n) h
  exact ⟨by omega,Nat.le_trans (Nat.add_le_add_left p _) old⟩

#print axioms roomSlab
#print axioms deckReturned
end WordRAM.FieldCPU.DonorScan
