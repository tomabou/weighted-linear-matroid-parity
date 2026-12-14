import PortEpochCleanMap
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


open PortGauge.Deck (key span)
open PortFreshBank (Space)
open PortGauge.Reroll (dimensions)

def recover (t : TensorBlocks.Table) :=
  PortRoster.prep t ;;ₚ block [.get 106 14,.inc 14,.get 107 14]

theorem recoverRun (sc : Scalars P) (wide : 128≤header t) (lay : PortRoster.Layout t u x)
    (b : PortClip.Live t u s x) :
    ∃y,Runs sc u (recover t) x y (45*physical u.n+28) ∧
      PortClip.Live t u s y ∧ Untouched x y 10 107 ∧
      y.index 106=x.index (queueBase t u+physical u.n) ∧
      y.index 107=x.index (queueBase t u+physical u.n+1) := by
  obtain ⟨m,r,k,f⟩:=PortRoster.prepRun sc lay
  let I:=queueBase t u+physical u.n
  have hi : 128≤I := by unfold I queueBase flags archive;omega
  have right : m.index 14=I:=f.right
  let y := setI (setI (setI m 106 (m.index I)) 14 (I+1)) 107 (m.index (I+1))
  have h:=straight sc u m [.get 106 14,.inc 14,.get 107 14]
  have eq : after sc m [.get 106 14,.inc 14,.get 107 14]=y:=by
    simp only [after,act,right,set_ne _ _ (show 14≠106 by decide),set_eq,
      set_ne _ _ (show I+1≠14 by omega),set_ne _ _ (show I+1≠106 by omega)]
    rfl
  rw [eq] at h
  have fixed (i : Nat) (g : i<10 ∨ 107<i) : y.index i=x.index i:=by
    unfold y;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact k.same _ (by omega)
  refine ⟨y,(r.seq h).mono (by change _+3≤_;unfold physical;omega),?_,⟨fixed,k.field,k.val,k.res⟩,?_,?_⟩
  · apply StencilPivotWindow.keep b
    · intro i g
      have p:=lay.room
      have bound : 128≤extent t u:=by unfold extent positions queueBase flags archive;omega
      change i<7 ∨ i=9 ∨ (header t≤i ∧ i<_) ∨ x.index (header t+1)≤i at g
      exact fixed _ (by omega)
    intro i _;exact congrFun k.field i
  · unfold y;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
    exact k.same I (by omega)
  unfold y;rw [set_eq]
  exact k.same (I+1) (by omega)

def mat (s : FiveStore.Store F) (N : Nat) (L : List Nat) :=
  chart s N (project N L) (project N L)

theorem keep (e : i∈L) (f : j∈L) (hi : i<N) (hj : j<N) :
    mat s N L i j=FiveStore.eval s i j := by
  simp only [mat,chart,project,if_pos e,if_pos f,PortGauge.Reroll.cell,if_pos (And.intro hi hj)]

theorem away (d : i∉L ∨ j∉L) :
    mat s N L i j=0 := by
  rcases d with d|d
  · simp only [mat,chart,project,if_neg d,PortGauge.Reroll.cell,Nat.lt_irrefl,false_and,if_false]
  simp only [mat,chart,project,if_neg d,PortGauge.Reroll.cell,Nat.lt_irrefl,and_false,if_false]

structure Moved (t : TensorBlocks.Table) (u : Input F P)
    (x y : Ctrl F P) : Prop where
  high : x.index (header t+1)≤y.index (header t+1)
  same : ∀i,archive t u.n≤i → i<y.index (header t+1) →
    i<queueBase t u ∨ positions t u≤i → y.index i=x.index i
  value : y.value=x.value
  result : y.result=x.result
  row : y.index 106=x.index 106
  col : y.index 107=x.index 107

def cleaned (t : TensorBlocks.Table) :=
  build t ;;ₚ PortGauge.Reroll.cmd t ;;ₚ recover t

def price (t : TensorBlocks.Table) (n : Nat) :=
  PortGauge.Reroll.cost t n + 100*physical n+59

theorem cleanRun (sc : Scalars P) (wide : 128≤header t)
    (lay : PortRoster.Layout t u x) (all : Shows (physical u.n) rr false U₁ U₂)
    (enc : PortRoster.Encoded t u rr x) (b : PortClip.Live t u s x) :
    ∃y,Runs sc u (cleaned t) x y (price t u.n) ∧ Moved t u x y ∧
      PortClip.Live t u (FiveStore.initial (mat s (physical u.n) (U₁++U₂))) y := by
  have n:= (dimensions b).2.2.2.2
  have hn : 2≤physical u.n:=by unfold physical;omega
  obtain ⟨z,p,f,maps,left,right⟩:=buildRun sc wide lay all enc
  obtain ⟨v,r,g⟩:=PortGauge.Reroll.run sc (f.buffer (by omega) lay b) maps
    (mat:=mat s (physical u.n) (U₁++U₂)) (fun _ _ _ _=>rfl)
  have l : header t+1<archive t u.n := by unfold archive;omega
  have e : key t u.n+2=archive t u.n:=by rw [span];unfold archive physical;omega
  have d : archive t u.n+6≤queueBase t u:=by unfold queueBase flags;omega
  have a : queueBase t u+2*physical u.n≤extent t u:=by unfold extent positions physical;omega
  have h : x.index (header t+1)≤v.index (header t+1):=by
    have v₁:=g.grown
    rw [f.ix _ (by omega) (by omega)] at v₁
    omega
  have room : extent t u+physical u.n≤v.index (header t+1) := Nat.le_trans lay.room h
  have k (i : Nat) (lo : archive t u.n≤i) (top : i<v.index (header t+1))
      (outside : i<queueBase t u ∨ positions t u≤i) : v.index i=x.index i:=by
    unfold positions at outside
    rw [g.keep i (by omega) top,f.ix i (by omega) (by unfold physical at hn ⊢;omega)]
  have vlay : PortRoster.Layout t u v :=
    ⟨g.live.live.dim,(k _ (by omega) (by omega) (by omega)).trans lay.pairs,lay.small,room⟩
  obtain ⟨y,a₁,b₁,u₁,r₁,c₁⟩:=recoverRun sc wide vlay g.live
  have hdr:=u₁.same (header t+1) (by omega)
  refine ⟨y,(p.seq (r.seq a₁)).mono (by unfold price;omega),
    ⟨by omega,fun i lo hi out=>(u₁.same _ (by omega)).trans (k i lo (by omega) out),
      u₁.val.trans (g.value.trans f.vm),u₁.res.trans (g.result.trans f.rm),?_,?_⟩,b₁⟩
  · rw [r₁,g.keep _ (by omega) (by omega),left]
  rw [c₁,g.keep _ (by omega) (by omega),right]

#print axioms cleanRun
#print axioms keep
#print axioms away
end Clean
end PortEpoch.Physical.Reader

