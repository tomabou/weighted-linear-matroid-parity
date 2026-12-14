import PortEpochMember
/-! The joint temporary bitmap resides in the second queue half.
Its construction costs N passes over L, irrespective of cut depth. -/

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

structure Ink (x y : Ctrl F P) (p N : Nat) : Prop where
  vals : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  same : ∀ i,i<12 ∨ 17≤i → i<p+N ∨ p+2*N≤i → y.index i=x.index i

structure Tint (x y : Ctrl F P) (p N : Nat) (L : List Nat) (j : Nat) : Prop
    extends Ink x y p N where
  pos : y.index 15=j
  endAt : y.index 16=p+N+j
  bits : ∀ i,i<j→y.index (p+N+i)=(decide (i∈L)).toNat

def markAtom : List Atom := [.save 16 14,.inc 15,.inc 16]
def color := member ;;ₚ block markAtom
def stencil := block [.lit 15 0,.mov 16 47] ;;ₚ loop (.le 40 15) color

theorem Ink.low (f : Ink x y p N) (lo : 128≤p) (j : Nat) (m : j<12 ∨ 17≤j)
    (n : j<128) : y.index j=x.index j := f.same _ m (by omega)

theorem tintRun (sc : Scalars P) (u : Input F P) (h : Tint x y p N L j) (lt : j<N)
    (data : Block x.index p L) (lo : 128≤p) (size : L.length≤N)
    (first : x.index 41=p) (last : x.index 23=p+L.length) :
    ∃ z, Runs sc u color y z (7*L.length+6) ∧ Tint x z p N L (j+1) := by
  have base:=(h.low lo 41 (by decide) (by decide)).trans first
  have stop:=(h.low lo 23 (by decide) (by decide)).trans last
  have data' : Block y.index (y.index 41) L := by
    rw [base]
    exact data.copy (fun i m k=>h.same _ (by omega) (by omega))
  obtain ⟨w,r,b,t⟩:=memberRun sc u data' (by omega) (by omega)
  let z:=after sc w markAtom
  rw [h.pos] at t
  have wp : w.index 16=p+N+j:=(b.same _ (by decide)).trans h.endAt
  have wi : w.index 15=j:=(b.same _ (by decide)).trans h.pos
  let v:=setI w (w.index 16) (w.index 14)
  have e : z=setI (setI v 15 (v.index 15+1)) 16 (v.index 16+1):=rfl
  have keep (k : Nat) (p₀ : k≠15) (p₁ : k≠16) (neq : k≠p+N+j) : z.index k=w.index k := by
    rw [e,set_ne _ _ p₁,set_ne _ _ p₀]
    exact set_ne _ _ (by omega)
  refine ⟨z,(r.seq (straight sc u w markAtom)).mono ?_,
    ⟨⟨b.vals.trans h.vals,b.field.trans h.field,b.res.trans h.res,?_⟩,?_,?_,?_⟩⟩
  · change 7*L.length+3+3≤_;omega
  · intro k a d
    rw [keep k (by omega) (by omega) (by omega),b.same _ (by omega),h.same _ a d]
  · rw [e,set_ne _ _ (by decide),set_eq]
    unfold v
    rw [set_ne _ _ (by omega),wi]
  · rw [e,set_eq]
    unfold v
    rw [set_ne _ _ (by omega),wp,Nat.add_assoc]
  · intro k m
    by_cases eq : k=j
    · subst k
      rw [e,set_ne _ _ (by omega),set_ne _ _ (by omega)]
      unfold v
      rw [wp,set_eq,t]
    rw [keep _ (by omega) (by omega) (by omega),b.same _ (by omega),h.bits _ (by omega)]

theorem stencilRun (sc : Scalars P) (u : Input F P)
    (data : Block x.index p L) (lo : 128≤p) (size : L.length≤N)
    (first : x.index 41=p) (last : x.index 23=p+L.length)
    (dim : x.index 40=N) (aux : x.index 47=p+N) :
    ∃ z, Runs sc u stencil x z (N*(7*L.length+8)+3) ∧ Tint x z p N L N := by
  let y:=after sc x [.lit 15 0,.mov 16 47]
  have ready : Tint x y p N L 0 := by
    refine ⟨⟨rfl,rfl,rfl,?_⟩,rfl,aux,fun _ e=>False.elim (by omega)⟩
    intro i m _
    simp only [y,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have openAt (j : Nat) (z : Ctrl F P) (v : Tint x z p N L j) :
      test z (.le 40 15) ↔ N≤j:=by rw [test,v.pos,v.low lo 40 (by decide) (by decide),dim]
  obtain ⟨z,r,h⟩:=iterate (sc:=sc) (u:=u) (n:=N) (k:=7*L.length+6)
      (d:=.le 40 15) (body:=color) (fun j y=>Tint x y p N L j) ready
      (fun j lt z v=>⟨fun h=>Nat.not_le_of_lt lt ((openAt j z v).mp h),
        tintRun sc u v lt data lo size first last⟩)
      (fun z v=>(openAt N z v).mpr (Nat.le_refl _))
  refine ⟨_,((straight sc u x [.lit 15 0,.mov 16 47]).seq r).mono ?_,h⟩
  change 2+(N*(7*L.length+8)+1)≤_;omega

#print axioms stencilRun

end PortEpoch.Physical.Reader

