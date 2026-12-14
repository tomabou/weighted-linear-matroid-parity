import PortPackBand
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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


def coatAtom := block [.save 26 1,.inc 26,.inc 27]
def coatLoop := loop (.le 1 27) coatAtom
def coat (d : Nat) := block [.mov 26 d,.lit 27 0] ;;ₚ coatLoop

structure Painted (x y : Ctrl F P) (U N n : Nat) : Prop extends Quiet x y where
  keep : ∀k,k≠26→k≠27→(k<U ∨ U+n≤k)→y.index k=x.index k
  paint : ∀i,i<n→y.index (U+i)=N

theorem Painted.low (h : Painted x y U N n) (lo : 49≤U)
    (k : Nat) (k₀ : k<49) (a : k≠26) (b : k≠27) : y.index k=x.index k :=
  h.keep k a b (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem coatLoopRun (sc : Scalars P) (u : Input F P) (lo : 49≤U)
    (dim : x.index 1=N) (cur : x.index 26=U) (rem : x.index 27+n=N) :
    ∃y,Runs sc u coatLoop x y (5*n+1) ∧ Painted x y U N n := by
  induction n generalizing x U with
  | zero =>
    have done : test x (.le 1 27) := by simp only [test];omega
    exact ⟨x,Runs.stop sc u done coatAtom,⟨⟨rfl,rfl,rfl⟩,fun _ _ _ _=>rfl,by simp⟩⟩
  | succ n ih =>
    have go : ¬test x (.le 1 27) := by simp only [test];omega
    let m:=setI (setI (setI x U N) 26 (U+1)) 27 (x.index 27+1)
    have run : Runs sc u coatAtom x m 3 := by
      have r:=straight sc u x [.save 26 1,.inc 26,.inc 27]
      simp only [after,act,cur,dim,set_ne _ _ (show 26≠U by omega),
        set_ne _ _ (show 27≠U by omega),set_ne _ _ (show 27≠26 by decide)] at r
      exact r
    have same (k:Nat) (a:k≠26) (b:k≠27) (c:k≠U) : m.index k=x.index k := by
      unfold m;rw [set_ne _ _ b,set_ne _ _ a,set_ne _ _ c]
    have e : m.index 1=N := (same _ (by decide) (by decide) (by omega)).trans dim
    have rest : m.index 27+n=N := by change x.index 27+1+n=N;omega
    obtain ⟨y,p,h⟩:=ih (U:=U+1) (by omega) e rfl rest
    refine ⟨y,(Runs.again go run p).mono (by omega),
      ⟨⟨h.field,h.value,h.result⟩,?_,?_⟩⟩
    · intro k a b c
      exact (h.keep _ a b (by omega)).trans (same _ a b (by omega))
    intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero,h.keep _ (by omega) (by omega) (by omega)]
      unfold m;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    | succ i =>
      rw [show U+i.succ=U+1+i by omega]
      exact h.paint _ (by omega)

theorem coatRun (sc : Scalars P) (u : Input F P) (lo : 49≤U)
    (dim : x.index 1=N) (base : x.index d=U) :
    ∃y,Runs sc u (coat d) x y (5*N+3) ∧ Painted x y U N N := by
  let m:=setI (setI x 26 U) 27 0
  have r : Runs sc u (block [.mov 26 d,.lit 27 0]) x m 2 := by
    have l:=straight sc u x [.mov 26 d,.lit 27 0]
    simp only [after,act,base] at l
    exact l
  obtain ⟨y,p,h⟩:=coatLoopRun (x:=m) (n:=N) sc u lo dim rfl (Nat.zero_add _)
  refine ⟨y,(r.seq p).mono (by omega),⟨⟨h.field,h.value,h.result⟩,?_,h.paint⟩⟩
  intro k a b c
  rw [h.keep _ a b c]
  unfold m;rw [set_ne _ _ b,set_ne _ _ a]

#print axioms coatRun
end PortGauge.Trim.Pack
