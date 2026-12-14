import PortPackLine
import PortShadowDual
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000

def clamp := block [.get 17 14] ;;ₚ fork (.le 1 17) (block [.lit 17 0]) (block [])
def locate (k : Nat) := clamp ;;ₚ Yard.runUp 12 16 17 k
def finish := block [.inc 14,.inc 15]
def payOne (rev : Bool) (k : Nat) := locate k ;;ₚ twin rev ;;ₚ finish
def debit (rev : Bool) (k : Nat) := loop (.le 1 15) (payOne rev k)
def select (a : Alias) (L : List Nat) (i : Nat) := if a.get i∈L then a.get i else 0

structure Aim (x y : Ctrl F P) (D : Nat) : Prop extends Quiet x y where
  same : ∀i,i≠11→i≠12→i≠17→y.index i=x.index i
  ptr : y.index 12=D
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem clampRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (reader : x.index (x.index 14)=address N a L i) (bound : ∀i∈L,i<N) :
    ∃ y,Runs sc u clamp x y 4 ∧ Quiet x y ∧
      (∀j,j≠17→y.index j=x.index j) ∧ y.index 17=select a L i ∧ y.index 17≤N := by
  let m:=setI x 17 (address N a L i)
  have l : Runs sc u (block [.get 17 14]) x m 1 := by
    have z:=straight sc u x [.get 17 14]
    simp only [after,act,reader] at z
    exact z
  by_cases e : a.get i∈L
  · have h:=bound _ e
    have val : m.index 17=a.get i := if_pos e
    have go : ¬test m (.le 1 17) := by
      rw [test,val];change ¬x.index 1≤_;omega
    exact ⟨m,(l.seq (Runs.no go (straight sc u m []) (block [.lit 17 0]))).mono (by decide),
      ⟨rfl,rfl,rfl⟩,fun _ hj=>set_ne _ _ hj,val.trans (if_pos e).symm,Nat.le_trans (Nat.le_of_eq val) (Nat.le_of_lt h)⟩
  have val : m.index 17=N := if_neg e
  have go : test m (.le 1 17) := by rw [test,val];exact Nat.le_of_eq dim
  refine ⟨setI m 17 0,(l.seq (Runs.yes go (straight sc u m [.lit 17 0]) (block []))).mono (by decide),
    ⟨rfl,rfl,rfl⟩,?_,(if_neg e).symm,Nat.zero_le _⟩
  exact fun _ hj=>(set_ne _ _ hj).trans (set_ne _ _ hj)

theorem locateRun (sc : Scalars P) (u : Input F P) (k : Nat) (width : k≤4)
    (dim : x.index 1=N) (start : x.index 16=D)
    (reader : x.index (x.index 14)=address N a L i) (bound : ∀i∈L,i<N) :
    ∃y,Runs sc u (locate k) x y (7*N+7) ∧ Aim x y (D+select a L i*k) := by
  obtain ⟨m,r,g,e,v,m₀⟩:=clampRun sc u dim reader bound
  obtain ⟨y,l,c⟩:=Yard.runUpRun sc u m 12 16 17 k (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  have cap : m.index 17*(k+3)≤N*7:=Nat.mul_le_mul m₀ (by omega)
  refine ⟨y,(r.seq l).mono (by omega),⟨g.link (YardQuiet c.toSame),
    fun _ a p q=>(c.kept _ a p).trans (e _ q),?_⟩⟩
  rw [c.out,e _ (by decide),start,v]

#print axioms locateRun
end PortGauge.Trim.Pack
