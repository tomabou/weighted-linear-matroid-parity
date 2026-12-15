import WordAuditFrozen
import WordAddressPrice
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)

open WordGram (Terms combination)
variable {m k j i r b v:Nat}


namespace Anchor
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Raw (relPrice Stable LowBank probe)
open ParityConnectGate (Below)
open PortChart.Exit.Doorway (Sites)
variable {w:Books P} {s:Frontline F P} {n:Nat} {f:Nat→Int} {buf:Nat→Nat→Int}

open WordOrbit.Address (axes)
open WordRelative.Source (Phase)
open WordOrbit (Invoice)
variable {bill:Bill} {δ:Lex P} {t:Tick F P} {c₀:Cursor sc u} {ls:List (Invoice F P)}

open WordOrbit.Address (advance fresh initial)
open WordRAM (Coord Store)
variable {name:Nat→Nat} {top:Nat} {mapping:Coord→Option Nat}

/-- Old unsealed masks keep all their physical handles, even if another
cut is cashed and that other slot is reused in the same transition. -/
structure Pinned (z x:Sheet F P) (name:Nat→Nat) (top:Nat) : Prop where
  ok:WordOrbit.Address.Fits x name top
  roots:Stable z.book x
  hold:∀k∈x.book.cs,¬Sealed x.line x.book k→∀i,x.book.sets k i=true→name i=initial z i

theorem pin (x:Sheet F P) : Pinned x x (initial x) (axes x).length :=
  ⟨WordOrbit.Address.start x,⟨WordOrbit.Raw.start _ _,fun _ _ _ _ _=>rfl⟩,fun _ _ _ _ _=>rfl⟩

theorem Pinned.next (h:Pinned z x name top) (p:Debit a D y E bill) :
    Pinned z y (advance x y name top) (top+(fresh x y).length) := by
  refine ⟨h.ok.next p,h.roots.advanceStep p,?_⟩
  intro k mk off i on
  obtain ⟨old,mask,_⟩:=WordOrbit.Raw.advance p (WordOrbit.Raw.start _ _) k mk off
  have free:¬Sealed x.line x.book k:=by
    intro v
    let sub:={x.book with cs:=x.book.cs.filter (fun j=>j≠k)}
    have prev:WordOrbit.Raw.Inherited sub x.line x.book:=by
      intro j m o
      have ne:j≠k:=by intro e;subst j;exact o v
      exact ⟨List.mem_filter.mpr ⟨m,decide_eq_true ne⟩,rfl,rfl⟩
    have e:k∈x.book.cs.filter (fun j=>j≠k):=(WordOrbit.Raw.advance p prev k mk off).1
    simp at e
  rw [mask] at on
  rw [WordOrbit.Address.atOld _ _ _ (a.state.mounted.st.escrow.loc.scope _ old _ on)]
  exact h.hold _ old free _ on

def matrix (z:Sheet F P) (buf:Nat→Nat→Int) (G:Nat) (mapping:Coord→Option Nat) : Store :=
  fun p d=>match (axes z)[p]?,mapping d with
  | some i,some l=>centerRow z.book buf G i l
  | _,_=>0

theorem matrix_bounded (z:Sheet F P) (buf:Nat→Nat→Int) (G:Nat) (mapping:Coord→Option Nat)
    (p:Nat) (d:Coord) : (matrix z buf G mapping p d).natAbs≤2 := by
  unfold matrix
  split
  next i l _ _=>have:=limited z.book buf G i l;omega
  decide

theorem vacant (p:Nat) (absent:(axes z).length≤p) (d:Coord) :
    matrix z buf n mapping p d=0 := by
  unfold matrix
  rw [List.getElem?_eq_none absent]

theorem matrix_get (old:i∈axes z) (d:Coord) :
    matrix z buf n mapping (initial z i) d=
      ((mapping d).map (centerRow z.book buf n i)).getD 0 := by
  unfold matrix WordOrbit.Address.initial
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr old),
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr old)]
  cases mapping d <;> rfl

theorem lookup (h:Pinned z x name top) (orig:Ready sc u z) (pre:Ready sc u x.pre)
    (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k) (child:Child x.book j k) :
    name (x.book.tip j)<(axes z).length ∧ ∀i∈chosen x j,name i<(axes z).length ∧
      ∀d,matrix z buf n mapping (name i) d-matrix z buf n mapping (name (x.book.tip j)) d=
        ((mapping d).map (bid z buf n x j i)).getD 0 := by
  have dk:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have tip:=h.hold _ sites.mem valid (x.book.tip j) (child.below _ (dk.both child.key).1)
  obtain ⟨m,mem⟩:=belongs orig h.roots pre sites valid child
  rw [tip]
  refine ⟨(WordOrbit.Address.start z).lt _ m,?_⟩
  intro i mi
  have on:=(List.mem_filter.mp mi).2
  rw [Bool.and_eq_true] at on
  rw [h.hold _ sites.mem valid _ (child.below _ on.1)]
  refine ⟨(WordOrbit.Address.start z).lt _ (mem mi),?_⟩
  intro d
  rw [matrix_get (mem mi),matrix_get m]
  cases mapping d
  · simp
  · rfl

#print axioms lookup
#print axioms Pinned.next
end Anchor
end WordAudit
