import PortEpochHit
/-! The chosen real union is tested against each live mask once.
Card links and masks are actual indirect addresses, not numerical IDs. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

structure Card (x : Ctrl F P) (N W : Nat) (w : Books P) (k J : Nat) : Prop where
  low : W+N≤J
  data : ∃ S M, W+N≤S ∧ W+N≤M ∧ x.index J=S ∧ x.index S=(w.link k).1 ∧
    x.index (S+1)=(w.link k).2 ∧ x.index (S+3)=M ∧
    ∀ i,i<N → x.index (M+i)=(w.sets k i).toNat

theorem Card.copy (c : Card x N p w k J)
    (keep : ∀ i,p+N≤i → y.index i=x.index i) : Card y N p w k J := by
  obtain ⟨s,m,b,d,r,a,f,o,t⟩:=c.data
  exact ⟨c.low,s,m,b,d,(keep _ c.low).trans r,(keep _ b).trans a,
    (keep _ (by omega)).trans f,(keep _ (by omega)).trans o,
    fun i h=>(keep _ (by omega)).trans (t i h)⟩

structure Table (x : Ctrl F P) (N W : Nat) (L : List Nat) : Prop where
  low : 128≤W
  base : x.index 47=W
  endAt : x.index 48=W+N
  zero : x.index 10=0
  bits : ∀ i,i<N→x.index (W+i)=(decide (i∈L)).toNat
  support : ∀ i∈L,i<N

theorem Table.copy (d : Table x N p L) (e : Print x y M 11 36)
    (lo : 128≤x.index 23) (hi : y.index 23≤p) : Table y N p L := by
  have l:=d.low
  refine ⟨d.low,(e.low lo 47 (by decide) (by decide) (by decide) (by decide)).trans d.base,
    (e.low lo 48 (by decide) (by decide) (by decide) (by decide)).trans d.endAt,
    (e.low lo 10 (by decide) (by decide) (by decide) (by decide)).trans d.zero,?_,d.support⟩
  intro j m
  exact (e.table _ (by omega) (by omega) (by omega)).trans (d.bits _ m)

def peek : List Atom := [.get 11 35,.mov 16 47,.lit 19 0]
def link : List Atom := [.get 12 11,.inc 11,.get 13 11]
def bits : List Atom := [.inc 11,.inc 11,.get 18 11]
def mount := block peek ;;ₚ block link ;;ₚ block bits

theorem mountRun (sc : Scalars P) (u : Input F P) (d : Table x N p L)
    (c : Card x N p w k (x.index 35)) :
    ∃ y, Runs sc u mount x y 9 ∧ Quiet x y 11 20 ∧ y.index 12=(w.link k).1 ∧
      y.index 13=(w.link k).2 ∧ y.index 19=0 ∧ y.index 16=p ∧ 128≤y.index 18 ∧
      (Present y N ↔ L.any (w.sets k)=true) := by
  obtain ⟨s,m,b,e,r,a,f,o,t⟩:=c.data
  have l:=d.low
  let v:=after sc x peek
  let z:=after sc v link
  let y:=after sc z bits
  have av : Quiet x v 11 20:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j h;simp only [v,after,peek,act];repeat rw [set_ne _ _ (by omega)]
  have az : Quiet v z 11 20:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j h;simp only [z,after,link,act];repeat rw [set_ne _ _ (by omega)]
  have ay : Quiet z y 11 20:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j h;simp only [y,after,bits,act];repeat rw [set_ne _ _ (by omega)]
  have q:=(av.trans az).trans ay
  have ident : v.index 11=s:=r
  have next : z.index 11=s+1:=congrArg (·+1) ident
  have pos : y.index 16=p:=d.base
  have ptr : y.index 18=m:=by
    change (setI (setI z 11 (z.index 11+1)) 11 (z.index 11+1+1)).index (z.index 11+1+1)=_
    rw [next,set_ne _ _ (by omega),set_ne _ _ (by omega),az.same _ (by omega),av.same _ (by omega)]
    exact o
  refine ⟨y,(straight sc u x peek).seq ((straight sc u v link).seq (straight sc u z bits)),
    q,?_,?_,rfl,pos,by omega,?_⟩
  · change v.index (v.index 11)=_
    rw [ident,av.same _ (by omega),a]
  · change (setI (setI v 12 (v.index (v.index 11))) 11 (v.index 11+1)).index (v.index 11+1)=_
    rw [ident,set_ne _ _ (by omega),set_ne _ _ (by omega),av.same _ (by omega),f]
  · have left (i : Nat) (m : i<N) : y.index (p+i)≠0 ↔ i∈L:=by
      rw [q.same _ (by omega),d.bits _ m]
      by_cases h : i∈L <;> simp [h]
    have right (i : Nat) (lt : i<N) : y.index (m+i)≠0 ↔ w.sets k i=true:=by
      rw [q.same _ (by omega),t _ lt]
      cases w.sets k i <;> decide
    rw [Present,pos,ptr,List.any_eq_true]
    constructor
    · rintro ⟨i,h,f,g⟩
      exact ⟨i,(left _ h).mp f,(right _ h).mp g⟩
    rintro ⟨i,f,g⟩
    have h:=d.support i f
    exact ⟨i,h,(left _ h).mpr f,(right _ h).mpr g⟩

#print axioms mountRun

end PortEpoch.Physical.Reader

