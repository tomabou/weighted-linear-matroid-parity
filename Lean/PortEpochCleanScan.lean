import PortEpochCleanCell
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


theorem Wins.thenDo {d e : Nat} (f : Wins x y p k) (g : Wins y z (p+k) d)
    (large : k+d≤e) : Wins x z p e :=
  ⟨fun i a b=>(g.ix _ a (by omega)).trans (f.ix _ a (by omega)),
    g.fm.trans f.fm,g.vm.trans f.vm,g.rm.trans f.rm⟩

theorem Wins.buffer (f : Wins x y (queueBase t u) k) (h : k≤2*physical u.n)
    (lay : PortRoster.Layout t u x) (b : PortClip.Live t u s x) :
    PortClip.Live t u s y := by
  apply StencilPivotWindow.keep b
  · intro i g
    have := PortRoster.bounds t u
    have a := (PortRoster.regions t u).terminal
    have d : archive t u.n≤queueBase t u := by unfold queueBase flags;omega
    have c := lay.room
    unfold physical at h
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<StencilPivotCursor.key (StencilStartup.directory t u.n) (64*u.n)) ∨
      x.index (header t+1)≤i at g
    exact f.ix _ (by omega) (by omega)
  intro i _
  exact congrFun f.fm i

theorem Wins.encoded (f : Wins x y (queueBase t u) k) (h : k≤2*physical u.n)
    (enc : PortRoster.Encoded t u rr x) : PortRoster.Encoded t u rr y := by
  have a : queueBase t u+2*physical u.n≤extent t u := by
    unfold extent positions physical;omega
  have l : 26<queueBase t u:=by unfold queueBase flags archive;have := StencilPivotWindow.ceiling t;omega
  exact fun i b=>(f.ix _ (by omega) (by omega)).trans (enc i b)

def beginLoop (t : TensorBlocks.Table) :=
  PortRoster.prep t ;;ₚ block [.mov 24 10,.mov 25 10]

theorem init (sc : Scalars P) (lay : PortRoster.Layout t u x) (L : List Nat) :
    ∃y,Runs sc u (beginLoop t) x y (45*physical u.n+27) ∧ Wins x y (queueBase t u) 0 ∧
      Place t u y L 0 := by
  obtain ⟨w,h,f,g⟩:=PortRoster.prepRun sc lay
  have l:=StencilPivotWindow.ceiling t
  let y := setI (setI w 24 (queueBase t u)) 25 (queueBase t u)
  have r:=straight sc u w [.mov 24 10,.mov 25 10]
  have d : after sc w [.mov 24 10,.mov 25 10]=y := by
    simp only [after,act,g.left,set_ne _ _ (show 10≠24 by decide)];rfl
  rw [d] at r
  have keep (i : Nat) (a:i≠24) (b:i≠25) : y.index i=w.index i := by
    unfold y;rw [set_ne _ _ b,set_ne _ _ a]
  refine ⟨y,(h.seq r).mono (by unfold physical;simp),⟨fun i k _=>
    (keep _ (by omega) (by omega)).trans (f.same i (by omega)),f.field,f.val,f.res⟩,
    (keep _ (by decide) (by decide)).trans g.left,(keep _ (by decide) (by decide)).trans g.zero,
    (keep _ (by decide) (by decide)).trans g.memory,(keep _ (by decide) (by decide)).trans g.cursor,
    (keep _ (by omega) (by omega)).trans g.dim,?_,?_,fun j h=>by omega⟩
  · unfold y;rw [set_ne _ _ (by decide),set_eq]
  unfold y;rw [set_eq]

def scan (t : TensorBlocks.Table) :=
  beginLoop t ;;ₚ loop (.le (header t) 15) (cell t)

theorem scanRun (sc : Scalars P) (wide : 128≤header t)
    (lay : PortRoster.Layout t u x) (all : Shows (physical u.n) rr false U₁ U₂)
    (enc : PortRoster.Encoded t u rr x) :
    ∃y,Runs sc u (scan t) x y (55*physical u.n+28) ∧
      Wins x y (queueBase t u) (physical u.n) ∧ Place t u y (U₁++U₂) (physical u.n) := by
  obtain ⟨z,r,f,d⟩:=init sc lay (U₁++U₂)
  let I := fun i y=>Wins x y (queueBase t u) i ∧ Place t u y (U₁++U₂) i
  have large : 128≤queueBase t u := by unfold queueBase flags archive;omega
  have start : I 0 z:=⟨f,d⟩
  have step (i : Nat) (hi : i<physical u.n) (y : Ctrl F P) (m : I i y) :
      ¬test y (.le (header t) 15) ∧ ∃z,Runs sc u (cell t) y z 8 ∧ I (i+1) z:=by
    obtain ⟨v,h,c,p⟩:=cellRun (sc:=sc) wide large all (m.1.encoded (by omega) enc) m.2 hi
    exact ⟨by rw [test,m.2.dim,m.2.cursor];omega,_,h,m.1.thenDo c (by omega),p⟩
  have stop (y : Ctrl F P) (m : I (physical u.n) y) : test y (.le (header t) 15):=by
    rw [test,m.2.dim,m.2.cursor];exact Nat.le_refl _
  obtain ⟨v,l,h⟩:=iterate I start step stop
  exact ⟨v,(r.seq l).mono (by omega),h⟩

#print axioms Wins.buffer
#print axioms scanRun
end Clean
end PortEpoch.Physical.Reader

