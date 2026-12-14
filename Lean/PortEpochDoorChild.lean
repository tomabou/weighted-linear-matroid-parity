import PortEpochDoorMaskView
/-! Test a single exposed child against the current real union.  The two
dummy marks are only made *past* the real range; later intersections
cannot see a pair emitted by an earlier intersection. -/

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


structure Bitmap (x : Ctrl F P) (N W : Nat) (L : List Nat) : Prop where
  low : 128≤W
  base : x.index 47=W
  endAt : x.index 48=W+N
  zero : x.index 10=0
  bits : Test x W N L
  support : ∀ i∈L,i<N

theorem mountChild (sc : Scalars P) (u : Input F P) (d : Bitmap x N p L)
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
      rw [q.same _ (by omega)];exact d.bits _ m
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


structure Effect (x y : Ctrl F P) (p n N : Nat) : Prop where
  vals : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  keep : ∀i,i<11∨35≤i→i<p+n∨p+N≤i→y.index i=x.index i

theorem Effect.trans (h : Effect x y p n N) (f : Effect y z p n N) : Effect x z p n N :=
  ⟨f.vals.trans h.vals,f.field.trans h.field,f.res.trans h.res,
    fun i a b=>(f.keep i a b).trans (h.keep i a b)⟩

theorem held (h : Quiet x y 11 35) : Effect x y p n N :=
  ⟨h.vals,h.field,h.res,fun i a _=>h.same i a⟩

theorem Effect.base (h : Effect x y p n N) (lo : 128≤p)
    (i : Nat) (hi : i<11∨35≤i) (lo' : i<128) : y.index i=x.index i:=
  h.keep i hi (by omega)

theorem Effect.hold (h : Effect x y p n N) (d : Bitmap x n p L) : Bitmap y n p L := by
  have l:=d.low
  exact ⟨l,(h.base l _ (by decide) (by decide)).trans d.base,
    (h.base l _ (by decide) (by decide)).trans d.endAt,(h.base l _ (by decide) (by decide)).trans d.zero,
    fun i f=>by rw [h.keep _ (by omega) (by omega)]; exact d.bits _ f,d.support⟩

def one (r : Nat) := block [.mov 20 47,.lit 21 1] ;;ₚ hop 20 r 1 ;;ₚ block [.save 20 21]

theorem oneRun (sc : Scalars P) (u : Input F P) (r : Nat) (small : 11<r) (big : r<20)
    (lo : 128≤p) (b : x.index 47=p) (atR : x.index r=i) (low : n≤i) (high : i<N) :
    ∃ y, Runs sc u (one r) x y (4*N+5) ∧ Effect x y p n N ∧
      (∀j,j<20→j≠11→y.index j=x.index j) ∧
      ∀a,a<N→(y.index (p+a)≠0 ↔ x.index (p+a)≠0 ∨ a=i) := by
  let v:=after sc x [.mov 20 47,.lit 21 1]
  have g : Quiet x v 20 22:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j h; unfold v; simp only [after,act]; rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have pos : v.index r=i:=(g.same _ (by omega)).trans atR
  obtain ⟨z,l,e,f,w,a,c⟩:=shift sc u v 20 r 1 (by omega) (by omega) (by omega)
  have adr : z.index 20=p+i:=by rw [a,pos,Nat.mul_one]; exact congrArg (·+i) b
  have val : z.index 21=1:=c _ (by decide) (by decide)
  let y:=setI z (p+i) 1
  have put : Runs sc u (block [.save 20 21]) z y 1:=by
    have put:=straight sc u z [.save 20 21]
    simp only [after,act,adr,val] at put
    exact put
  have eq (j:Nat) (a:j≠20) (b:j≠21) (d:j≠11) (n:j≠p+i) : y.index j=x.index j:=by
    unfold y;rw [set_ne _ _ n,c _ a d,g.same _ (by omega)]
  rw [pos] at l
  refine ⟨y,((straight sc u x [.mov 20 47,.lit 21 1]).seq (l.seq put)).mono ?_,
    ⟨e,f,w,fun j a b=>eq _ (by omega) (by omega) (by omega) (by omega)⟩,
    fun j a b=>eq _ (by omega) (by omega) b (by omega),?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  intro j _
  by_cases h : j=i
  · subst j;rw [show y.index (p+i)=1 from set_eq z _ _];simp
  rw [eq _ (by omega) (by omega) (by omega) (by omega),or_iff_left h]

#print axioms oneRun
#print axioms mountChild
end Bit
end PortEpoch.Physical.Reader
