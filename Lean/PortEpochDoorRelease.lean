import PortEpochDoorAtom
/-! Recover the pivot pair and unmasked bud directly from the
winning descriptor. This helper is reusable after a rank call. -/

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
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}

variable {M₀ : Nat}

theorem readReleaseSlot (sc : Scalars P) (u : Input F P)
    (atP : x.index 12=p) (cell : x.index p=S)
    (data : Saved x N S M₀ T U w k q) (lo : 128≤S) :
    ∃ y,Runs sc u (block unpack) x y 8 ∧ Quiet x y 11 35 ∧
      y.index 12=S ∧ y.index 13=(w.link k).1 ∧ y.index 14=(w.link k).2 ∧ y.index 15=M₀ := by
  let v:=setI x 12 S
  have first : act sc x (.get 12 12)=v:=by rw [act,atP,cell]
  let b:=setI v 15 S
  have g:b.index S=(w.link k).1:=by
    unfold b v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),data.first]
  let c:=setI (setI b 13 (b.index S)) 15 (S+1)
  have j:c.index (S+1)=(w.link k).2:=by
    unfold c b v;repeat rw [set_ne _ _ (by omega)]
    exact data.second
  let d:=setI (setI (setI c 14 (c.index (S+1))) 15 (S+2)) 15 (S+3)
  have f:d.index (S+3)=M₀:=by
    unfold d c b v;repeat rw [set_ne _ _ (by omega)]
    exact data.mask
  refine ⟨_,straight sc u x unpack,qblock sc x unpack (by decide),?_⟩
  rw [unpack,after,first]
  exact ⟨rfl,g,j,f⟩


theorem readReleaseSide (sc : Scalars P) (u : Input F P) (z : x.index 10=0)
    (l : x.index 13=(w.link k).1) (r : x.index 14=(w.link k).2)
    (b : x.index (x.index 15)=(w.sets k (w.link k).1).toNat) :
    ∃ y,Runs sc u side x y 4 ∧ Quiet x y 15 35 ∧ y.index 34=w.stalk k := by
  let a:=setI x 15 (x.index (x.index 15))
  have go:Runs sc u (block [.get 15 15]) x a 1:=straight sc u _ _
  cases e:w.sets k (w.link k).1 with
  | false =>
    have yes:test a (.le 15 10):=by rw [e] at b;change x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 34 13]
    have m:Quiet x f 15 35:=
      ⟨rfl,rfl,rfl,fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]⟩
    refine ⟨_,(go.seq (Runs.yes yes (straight sc u a [.mov 34 13]) _)).mono (by decide),m,?_⟩
    rw [Books.stalk,e];exact l
  | true =>
    have no:¬test a (.le 15 10):=by rw [e] at b;change ¬x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 34 14]
    have m:Quiet x f 15 35:=
      ⟨rfl,rfl,rfl,fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]⟩
    refine ⟨_,(go.seq (Runs.no no (straight sc u a [.mov 34 14]) _)).mono (by decide),m,?_⟩
    rw [Books.stalk,e];exact r


theorem releaseCore (sc : Scalars P) (u : Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (zero : x.index 10=0) (lo : 128≤R)
    (pointer : x.index (zeroCell R (physical u.n))=S)
    (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (small : (w.link k).1<physical u.n) :
    ∃ y,Runs sc u root x y (48*physical u.n+17) ∧
      Quiet x y 11 35 ∧ y.index 13=(w.link k).1 ∧ y.index 14=(w.link k).2 ∧ y.index 34=w.stalk k := by
  obtain ⟨z,r,t⟩:=atRun sc u x 12 42 41 (by decide) (by decide)
  have c : Quiet x z 11 35:=⟨t.val,t.field,t.res,fun _ _=>t.fix _ (by omega) (by omega)⟩
  have point : z.index 12=zeroCell R (physical u.n):=by rw [t.sum,sz,inputs,mark,zeroCell];omega
  have copy : Saved z (physical u.n) S M₀ T U w k q:=
    data.move (fun _ l _=>t.fix _ (by omega) (by omega))
      (fun _ l _=>t.fix _ (by omega) (by omega)) (by unfold PortGauge.Deck.value;rw [t.val])
  obtain ⟨v,d,b,_,first,second,mask⟩:=readReleaseSlot sc u point
    ((c.same _ (by unfold zeroCell;omega)).trans pointer) copy lc
  obtain ⟨q,p,e,g,h,i,f⟩:=shift sc u v 15 13 1 (by decide) (by decide) (by decide)
  have br : Quiet v q 11 35:=⟨e,g,h,fun _ _=>f _ (by omega) (by omega)⟩
  have chain:=(c.trans b).trans br
  have addr : q.index 15=M₀+(w.link k).1:=by rw [i,mask,first,Nat.mul_one]
  have bits : q.index (q.index 15)=(w.sets k (w.link k).1).toNat := by
    rw [addr,chain.same _ (by omega),data.bits _ small]
  obtain ⟨y,a,j,m⟩:=readReleaseSide sc u ((chain.same 10 (by decide)).trans zero)
    ((f 13 (by decide) (by decide)).trans first) ((f 14 (by decide) (by decide)).trans second) bits
  rw [sz] at r
  rw [first] at p
  refine ⟨_,((r.seq d).seq (p.seq a)).mono (by omega),chain.trans ⟨j.vals,j.field,j.res,fun _ _=>j.same _ (by omega)⟩,
    (j.same _ (by decide)).trans ((f _ (by decide) (by decide)).trans first),
    (j.same _ (by decide)).trans ((f _ (by decide) (by decide)).trans second),m⟩



def release := block [.lit 10 0] ;;ₚ root ;;ₚ block [.mov 22 13,.mov 23 14,.mov 24 34]

theorem readRelease (sc : Scalars P) (u : Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (lo : 128≤R)
    (pointer : x.index (zeroCell R (physical u.n))=S)
    (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (small : (w.link k).1<physical u.n) :
    ∃y,Runs sc u release x y (48*physical u.n+24) ∧ Quiet x y 10 35 ∧
      y.index 22=(w.link k).1 ∧ y.index 23=(w.link k).2 ∧ y.index 24=w.stalk k := by
  let v:=setI x 10 0
  have e : Quiet x v 10 35:=⟨rfl,rfl,rfl,fun _ _=>set_ne _ _ (by omega)⟩
  have dv : Saved v (physical u.n) S M₀ T U w k q := data.move
    (fun _ _ _=>e.same _ (by omega)) (fun _ _ _=>e.same _ (by omega)) rfl
  obtain ⟨y,r,c,f,g,a⟩:=releaseCore sc u (x:=v) sz inputs rfl lo
    ((e.same _ (by unfold zeroCell;omega)).trans pointer) dv lc lm small
  have f₁:Quiet x y 10 35:=e.trans ⟨c.vals,c.field,c.res,fun _ _=>c.same _ (by omega)⟩
  refine ⟨_,((straight sc u x [.lit 10 0]).seq (r.seq
    (straight sc u y [.mov 22 13,.mov 23 14,.mov 24 34]))).mono ?_,
    f₁.trans (qblock sc y _ (by decide)),f,g,a⟩
  simp only [List.length_cons,List.length_nil];omega

#print axioms readRelease
end Bit
end PortEpoch.Physical.Reader
