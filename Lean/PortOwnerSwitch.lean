import PortOwnerReach
/-! One physical orientation switch selects the correct exterior marker by a real installed mask bit, including both row/column cases. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

variable {U o : Nat}
open PortGauge.Trim.Yard.Files (Saved)
open PortChart.Exit.Reopen (bud)

def signal := block [.get 30 30,.get 29 28,.lit 33 1,.lit 35 0,.mov 36 1,.inc 36] ;;ₚ
  fork (.le 29 35) (block [.mov 34 20,.inc 34]) (block [.mov 34 21,.inc 34])
def prime := (getCard ;;ₚ point) ;;ₚ signal

structure Aligned (x : Ctrl F P) (w : Books P) (k V N M : Nat) : Prop where
  row : x.index 30=layer V N (w.link k).1
  top : x.index 31=crowns V N
  mask : x.index 32=M
  cur : x.index 33=1
  tag : x.index 34=1+bud w k
  zero : x.index 35=0
  stop : x.index 36=1+N

theorem signalRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (a : AtRow x w k V N M)
    (table : x.index (atlas V N+(w.link k).1)=layer V N (w.link k).1)
    (bits : x.index (M+(w.link k).1)=(w.sets k (w.link k).1).toNat)
    (hi : 49≤M) :
    ∃y,Runs sc u signal x y 10 ∧ Same x y ∧ Aligned y w k V N M := by
  let z:=setI (setI (setI (setI (setI (setI x 30 (layer V N (w.link k).1))
    29 (w.sets k (w.link k).1).toNat) 33 1) 35 0) 36 N) 36 (N+1)
  have c : Runs sc u (block [.get 30 30,.get 29 28,.lit 33 1,.lit 35 0,.mov 36 1,.inc 36]) x z 6 := by
    have e : after sc x [.get 30 30,.get 29 28,.lit 33 1,.lit 35 0,.mov 36 1,.inc 36]=z := by
      simp [after,act,setI,put,z,dim,a.row,a.bit,table,bits,show M+(w.link k).1≠30 by omega]
    rw [←e]
    exact straight sc u x _
  let y:=setI (setI z 34 (bud w k)) 34 (bud w k+1)
  have q : Runs sc u (fork (.le 29 35) (block [.mov 34 20,.inc 34]) (block [.mov 34 21,.inc 34])) z y 4 := by
    have p : z.index 29=(w.sets k (w.link k).1).toNat:=rfl
    have z₀ : z.index 35=0:=rfl
    cases b : w.sets k (w.link k).1 with
    | false =>
      have t : test z (.le 29 35):=by rw [test,p,b,z₀];decide
      have n : z.index 20=bud w k:=by rw [bud,b];exact a.left
      have e : after sc z [.mov 34 20,.inc 34]=y := by simp [after,act,y,setI,put,n]
      have s:=straight sc u z [.mov 34 20,.inc 34]
      rw [e] at s
      exact (Runs.yes t s _).mono (by decide)
    | true =>
      have t : ¬test z (.le 29 35):=by rw [test,p,b,z₀];decide
      have n : z.index 21=bud w k:=by rw [bud,b];exact a.right
      have e : after sc z [.mov 34 21,.inc 34]=y := by simp [after,act,y,setI,put,n]
      have s:=straight sc u z [.mov 34 21,.inc 34]
      rw [e] at s
      exact (Runs.no t s _).mono (by decide)
  refine ⟨y,c.seq q,⟨?_,rfl,rfl,rfl⟩,rfl,a.top,a.mask,rfl,?_,rfl,?_⟩
  · intro i h
    unfold core at h
    unfold y z
    repeat rw [set_ne _ _ (by omega)]
  · exact Nat.add_comm _ _
  exact Nat.add_comm _ _

theorem primeRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (card : x.index 27=S) (sa : x.index 26=atlas V N) (base : Base x N R V)
    (p : Saved x N S M T U w k o) (first : (w.link k).1<N) (low : 49≤S) (late : 49≤M) (sep : 49≤V) :
    ∃y,Runs sc u prime x y (12*N+26) ∧ Same x y ∧ Aligned y w k V N M := by
  obtain ⟨a,c,l,r⟩:=getCardRun sc u low p card
  obtain ⟨b,z,g,q⟩:=pointRun sc u ((l.keep _ (by unfold core;decide)).trans dim)
    ((l.keep _ (by unfold core;decide)).trans sa) r first
  have v:=l.trans g
  obtain ⟨y,s,f,w⟩:=signalRun sc u ((v.keep _ (by unfold core;decide)).trans dim) q
    ((v.keep _ (by unfold core atlas;omega)).trans (base.rows _ first))
    ((v.keep _ (by unfold core;omega)).trans (p.bits _ first)) late
  exact ⟨y,((c.seq z).seq s).mono (by omega),v.trans f,w⟩

#print axioms primeRun
end Machine

end PortOwnerView

