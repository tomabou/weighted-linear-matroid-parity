import BoardGaugeFee
/-! Bare constituents reconstructed directly from DF1, with the actual line signs. -/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

variable (font : Typeface u s.desk) (free : Free u s.desk s.mark)
  (flat : PlainCase u w k i) (inside : w.sets k i=true)
include h mk pay flat inside even
omit pay in
theorem pairPosition (eq : x/2=i/2) :
    x∈h.board.w.panel ∧ w.sets k x=true ∧ x≠T ∧ (Key) x=i/2 ∧
      H w x+w.q k=w.p x := by
  have m := PortLaunch.fullPair even flat.small
  have shift (y : Nat) (hy : y/2=i/2) : y=2*(i/2) ∨ y=2*(i/2)+1 := by omega
  have real : x∈ends (graph u) := ParityTight.ends_iff.mpr ⟨_,m,shift x eq⟩
  have same : ∀ j∈w.cs,w.sets j x=w.sets j i := by
    intro j mj
    have both := h.escrow.real _ mj _ m
    change w.sets j (2*(i/2))=w.sets j (2*(i/2)+1) at both
    have a := shift x eq
    have b := shift i rfl
    grind only
  have on := (same k mk).trans inside
  have price := h.lonePayment mk on
    (fun j mj=>(same j (List.mem_of_mem_erase mj)).trans (flat.bare j mj))
  refine ⟨List.mem_append_left _ real,on,(h.realGate mk real).2,flat.keys _ eq,?_⟩
  change (w.p x-depth w.sets w.q w.cs x)+w.q k=w.p x
  rw [price]
  grind only

omit h mk pay inside even [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem plainWall : ((Pack) ((Key) i)).site i := by
  rw [flat.keys i rfl,splitPool,ite_eq_left flat.small]
  change i=2*(i/2) ∨ i∈[ForestLine.mate (2*(i/2))]
  rw [List.mem_singleton]
  unfold ForestLine.mate
  omega

include free font in
theorem plainNode :
    InChild h.refreshed k (Key) ((Pack) ((Key) i)) ((Key) i) := by
  have line := PortLaunch.fullPair even flat.small
  have lft := h.pairPosition (x:=2*(i/2)) mk even flat inside (by omega)
  have rgt := h.pairPosition (x:=2*(i/2)+1) mk even flat inside (by omega)
  have owner := ((h.tagAll mk pay (h.rowOrder.mem_iff.mpr lft.1)).mp lft.2.1).1
  have no : ParityDefect.single s.desk.shelf.B (ParityCode.pair (i/2))=false := by
    apply Bool.eq_false_iff.mpr
    intro one
    have empty : s.mark ((A).g.block (2*(i/2)))=none := free _ line one
    rw [owner,(h.flag mk pay).1] at empty
    contradiction
  have charge := h.ordinaryFee even flat.small no
  have signed : w.p i+w.p (ForestLine.mate i)=w.p (2*(i/2)+1)+w.p (2*(i/2)) := by
    have each : (i=2*(i/2) ∧ ForestLine.mate i=2*(i/2)+1) ∨
        (i=2*(i/2)+1 ∧ ForestLine.mate i=2*(i/2)) := by unfold ForestLine.mate;omega
    rcases each with ⟨x,y⟩|⟨x,y⟩
    all_goals grind only
  rw [signed] at charge
  rw [flat.keys i rfl,splitPool,ite_eq_left flat.small,Desk.pairRoster,
    show ForestLine.mate (2*(i/2))=2*(i/2)+1 by unfold ForestLine.mate;omega]
  refine ⟨by simp,⟨_,List.mem_singleton_self _⟩,?_,?_⟩
  · intro y pos
    have eq : y/2=i/2 := by
      change y=2*(i/2) ∨ y∈[2*(i/2)+1] at pos
      rw [List.mem_singleton] at pos
      omega
    obtain ⟨ax,on,nt,key0,_⟩ := h.pairPosition mk even flat inside eq
    exact ⟨ax,on,nt,key0⟩
  change ∃ n : Node Nat (A).ls (fun y=>(A).Own ((A).g.block D) y ∧
      (Key) (2*y)=i/2), (∀y,n.live y ↔ y∈[2*(i/2)+1]) ∧ n.Normal (A).sign ∧
        n.Price sc (fun x=> H w x + w.q k) (-(H w (2*(i/2))+w.q k))
  rw [font.list,font.sign]
  let z := coeff s.desk.shelf.B (i/2)
  have small : -2≤z ∧ z≤2 ∧ z≠0 := by
    unfold z ForestLine.coeff ParityGrowth.sign
    split <;> decide
  have ok : Good (List.range (grand u)) (coeff s.desk.shelf.B)
      (fun y=>(A).Own ((A).g.block D) y ∧ (Key) (2*y)=i/2) (ParityGrowth.digit (i/2) z) := by
    refine ⟨⟨i/2,by rw [ParityGrowth.digit,ite_eq_left rfl];exact small.2.2⟩,?_,?_⟩
    · intro j nz
      have eq : j=i/2 := Classical.byContradiction (fun ne=>nz (ite_eq_right ne))
      subst j
      exact ⟨⟨(font.owner _ (List.mem_range.mpr flat.small)).trans owner,lft.2.2.2.1⟩,
        List.mem_range.mpr flat.small,ite_eq_left rfl⟩
    intro j
    rw [ParityGrowth.digit]
    split
    · exact ⟨small.1,small.2.1⟩
    decide
  refine ⟨⟨fun x=>x=2*(i/2)+1,fun _=>ParityGrowth.digit (i/2) z,
      fun _ _=>ok.foot,fun _ _ e f _=>e.trans f.symm⟩,
      fun _=>List.mem_singleton.symm,fun _ _=>ok,?_⟩
  intro y e
  change y=2*(i/2)+1 at e
  dsimp only
  rw [e,lft.2.2.2.2,rgt.2.2.2.2,show w.p (2*(i/2)+1)- -w.p (2*(i/2)) =
    w.p (2*(i/2)+1)+w.p (2*(i/2)) by grind only]
  exact charge

#print axioms pairPosition
#print axioms plainWall
#print axioms plainNode
end PortChart.Exit.Station
