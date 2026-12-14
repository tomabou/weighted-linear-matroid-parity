import PortEpochLoad
/-! Materialize both queue endpoints and live directory offsets. -/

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

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

def route := (atStep 42 36 256 ;;ₚ atStep 45 36 298) ;;ₚ
  (atStep 47 41 1 ;;ₚ atStep 48 41 2)
def endsOf : List Atom := [.get 35 45,.inc 45,.get 46 45]
def query := block endsOf ;;ₚ hop 35 1 8

structure Routed (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop
    extends Init t u R x where
  marks : x.index 42=mark u.n R
  file : x.index 45=rootCell R (physical u.n)
  mask : x.index 47=queueBase t u+physical u.n
  finish : x.index 48=queueBase t u+physical u.n+physical u.n

theorem routeRun (sc : Scalars P) (d : Init t u R x) (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u route x y (569*physical u.n+12) ∧ Clean x y ∧ Routed t u R y := by
  obtain ⟨b,w,r⟩:=atRun sc u x 42 36 256 (by decide) (by decide)
  obtain ⟨c,j,s⟩:=atRun sc u b 45 36 298 (by decide) (by decide)
  obtain ⟨e,q,m⟩:=atRun sc u c 47 41 1 (by decide) (by decide)
  obtain ⟨y,o,k⟩:=atRun sc u e 48 41 2 (by decide) (by decide)
  have same (i : Nat) (lo : i≠11) (p : i≠42) (v : i≠45) (f : i≠47) (g : i≠48) :
      y.index i=x.index i :=
    (k.fix _ g lo).trans ((m.fix _ f lo).trans ((s.fix _ v lo).trans (r.fix _ p lo)))
  have s0 (i : Nat) (h : i=10∨i=22∨i=23∨i=36∨i=40∨i=41∨i=43∨i=44) : y.index i=x.index i :=
    same _ (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,((w.seq j).seq (q.seq o)).mono ?_,
    ((unchanged r (by decide)).trans (unchanged s (by decide))).trans
      ((unchanged m (by decide)).trans (unchanged k (by decide))),
    ⟨⟨(s0 _ (by decide)).trans d.zero,(s0 _ (by decide)).trans d.count0,
     (s0 _ (by decide)).trans d.first,(s0 _ (by decide)).trans d.arena,(s0 _ (by decide)).trans d.dim,
     (s0 _ (by decide)).trans d.price,(s0 _ (by decide)).trans d.cnt,(s0 _ (by decide)).trans d.twice⟩,
    ?_,?_,?_,?_⟩⟩
  · rw [m.fix 1 (by decide) (by decide),s.fix 1 (by decide) (by decide),
      r.fix 1 (by decide) (by decide),dim]
    omega
  · rw [k.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      s.fix _ (by decide) (by decide),r.sum,d.arena,dim,mark,Nat.mul_comm]
  · rw [k.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),s.sum,
      r.fix _ (by decide) (by decide),r.fix _ (by decide) (by decide),d.arena,dim,rootCell,Nat.mul_comm]
  · rw [k.fix _ (by decide) (by decide),m.sum,s.fix _ (by decide) (by decide),
      s.fix _ (by decide) (by decide),r.fix _ (by decide) (by decide),
      r.fix _ (by decide) (by decide),d.price,dim,Nat.mul_one]
  · rw [k.sum,m.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      s.fix _ (by decide) (by decide),s.fix _ (by decide) (by decide),r.fix _ (by decide) (by decide),
      r.fix _ (by decide) (by decide),d.price,dim]
    omega

theorem queryRun (sc : Scalars P) (u : Input F P) (large : 128≤R)
    (reg : Registry x N R V n) (base : x.index 45=rootCell R N) (dim : x.index 1=N) :
    ∃ y,Runs sc u query x y (11*N+5) ∧ Clean x y ∧ y.index 35=V+8*N ∧
    y.index 46=V+8*N+4*n ∧ ∀i,i≠35→i≠45→i≠46→i≠11→y.index i=x.index i := by
  let b:=after sc x endsOf
  have f : b.index 35=V:=(congrArg x.index base).trans reg.base
  have r : b.index 46=V+8*N+4*n:=by
    have hi : 128≤rootCell R N:=by unfold rootCell;omega
    change (setI (setI x 35 (x.index (x.index 45))) 45 (x.index 45+1)).index (x.index 45+1)=_
    rw [base,set_ne _ _ (by omega),set_ne _ _ (by omega),reg.endAt]
  obtain ⟨y,s,p,q,a,w,h⟩:=shift sc u b 35 1 8 (by decide) (by decide) (by decide)
  have prep : b.index 1=N:=dim
  have keep (i : Nat) (l : i≠35) (z : i≠45) (k : i≠46) (n : i≠11) : y.index i=x.index i:=by
    rw [h _ l n]
    simp only [b,after,endsOf,act]
    rw [set_ne _ _ k,set_ne _ _ z,set_ne _ _ l]
  refine ⟨_,((straight sc u x endsOf).seq s).mono ?_,
    ⟨p,q,a,fun _ _=>keep _ (by omega) (by omega) (by omega) (by omega)⟩,
    ?_,(h _ (by decide) (by decide)).trans r,keep⟩
  · change 3+(b.index 1*(8+3)+2)≤_;omega
  · rw [w,f,prep,Nat.mul_comm]

#print axioms routeRun
#print axioms queryRun

end PortEpoch.Physical.Reader

