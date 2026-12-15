import WordGaugeMarch
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}


def erase (p : Nat) := Cmd.loop .inner (.reg .terms) (putAt p (readAt 0) .zero)
def arm (p : Nat) (r : Reg) := Cmd.both (erase p) (launch p r)
def bill (p N : Nat) := 4+N*(17+(1+2*p)+20+1+1+3)+price p N

theorem clear (a : Const ρ) (m : Links h N g) (len : atReg ρ .terms N) (lp : 5≤p ∧ p≤6) :
    ∃z,Exec h ρ (erase p) z (4+N*(17+(1+2*p)+20+1+1+3)) ∧ Frame h z 8 p ∧
      ∀k,Seen (block g) N k→get z .gram 8 p k=0 := by
  apply GaugeClass.loop len (fun j y=>Frame h y 8 p ∧
    ∀k,Seen (block g) j k→get y .gram 8 p k=0) ⟨.id,by simp [Seen]⟩
  intro i mi y t
  have cc : Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have ss : Small b 8:=a.space.down (by decide)
  have sp := ss.down (show p≤8 by omega)
  have r:=(m.shift ss t.1 (by omega)).rows
  obtain ⟨e,sm⟩:=trackRead cc r (show i<N+1 by omega) (one_bound (len.small.down (Nat.le_of_lt mi))) (by decide)
  refine ⟨_,.store (cc.literal _ (by decide)) (cc.literal _ (by omega)) e zero_read,t.1.put _ _,?_⟩
  rintro k ⟨j,u,rfl⟩
  by_cases eq:block g j=block g i
  · rw [eq];exact written ss sp sm fits_zero
  have lt : j<i:=by have ne:j≠i:=fun h=>eq (congrArg _ h);omega
  have fit : Fits b (block g j):=by rw [←r j (by omega)];exact Subtype.property _
  rw [read_put _ _ _ ss sp (show Small b (block g j) from fit) _ _ _ (nat_fits small_zero),ite_eq_right (by grind)]
  exact t.2 _ ⟨j,lt,rfl⟩

def Reads (g : Birth F P) (U : Units g.desk.s.g Nat) (h : Mem b) (N p i : Nat) :=
  ∀k, Seen (block g) N (k+1)→Small b (k+1)→get h .gram 8 p (k+1)=hit U k i

theorem buildArm (a : Const ρ) (sz : Small b (N+1)) (v : Valid N g U) (lp : 5≤p ∧ p≤6)
    (m : Links h N g) (start : atReg ρ R i) (s : g.desk.s.g.role i=.plus) (len : atReg ρ .terms N) :
    ∃z,Exec h ρ (arm p R) z (bill p N) ∧ Span h z p ∧ Reads g U z N p i := by
  obtain ⟨y,e,fr,w⟩:=clear a m len lp
  obtain ⟨z,r,t,u⟩:=march a sz v lp (m.shift (a.space.down (by decide)) fr (by omega))
    start s len (fun _ vis _=>w _ vis)
  exact ⟨_,.both e r,(Span.first fr (.inr rfl)).trans t,u⟩

def arms := Cmd.both (arm 5 .blocks) (arm 6 .width)
structure Forest (h : Mem b) (N : Nat) (g : Birth F P) : Prop where
  rows : tracks h 0 N (block g)
  read : ∀i<N,i∈g.desk.shelf.axes →
    0≤get h .gram 8 5 (block g i) ∧ 0≤get h .gram 8 6 (block g i) ∧
    (get h .gram 8 5 (block g i)≠get h .gram 8 6 (block g i) ↔ g.desk.s.g.block i∈keys g)

theorem double (a : Const ρ) (sz : Small b (N+1)) (v : Valid N g U)
    (m : Links h N g) (x : atReg ρ .blocks i) (y : atReg ρ .width j)
    (tree : Fork U i j g.fork) (len : atReg ρ .terms N) :
    ∃r z,Exec h ρ arms z (bill 5 N+bill 6 N) ∧ Span h r 5 ∧ Span r z 6 ∧ Forest z N g := by
  have ss : Small b 8:=a.space.down (by decide)
  obtain ⟨r,f,t,l⟩:=buildArm a sz v (p:=5) (by decide) m x (ParitySenderTrack.finish tree.left) len
  obtain ⟨z,n,q,right⟩:=buildArm a sz v (p:=6) (by decide) (t.links ss (by decide) m) y
    (ParitySenderTrack.finish tree.right) len
  have rr:=(q.links ss (by decide) (t.links ss (by decide) m)).rows
  refine ⟨r,z,.both f n,t,q,fun i h=>rr i (by omega),?_⟩
  intro c mc live
  have eq:block g c=g.desk.s.g.block c+1:=ite_eq_left live
  have h₀ : Seen (block g) N (g.desk.s.g.block c+1):=⟨c,mc,eq⟩
  have fit : Fits b (g.desk.s.g.block c+1:Nat):=by rw [←eq,←rr c (by omega)];exact Subtype.property _
  rw [q.gr _ ss _ (ss.down (by decide)) (by decide),eq,l _ h₀ fit,right _ h₀ fit]
  refine ⟨by omega,by omega,?_⟩
  exact (not_congr Int.ofNat_inj).trans (WordOrbit.Stamp.Arm.apart tree)

#print axioms double
end Double
end WordRAM.Native.Low32.Chrono
