import PortEpochDoorQualify
/-! An actual RAM branch charges no scanning at an inactive gate.
In particular, this does not put the number of Boolean membership
queries under an implicit uncosted machine primitive. -/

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

variable {ask : Nat → Bool}
def linkPush := qualify ;;ₚ block jump4
def traverse := loop (.le 46 35) linkPush

structure Tag (x : Ctrl F P) (p n N : Nat) (w : Books P) (ask : Nat → Bool)
    (j J : Nat) : Prop where
  limits : Limits w j n N
  card : Card x n p w j J
  tag : Label x p N w j J (ask j)
  hard : p+N≤J ∧ ∃S M,p+N≤S ∧ p+N≤M ∧ x.index J=S ∧ x.index S=(w.link j).1 ∧
    x.index (S+1)=(w.link j).2 ∧ x.index (S+3)=M ∧
    ∀i,i<n→x.index (M+i)=(w.sets j i).toNat

theorem Tag.copy (h : Tag x p n N w ask j J)
    (keep : ∀i,p+N≤i→y.index i=x.index i) : Tag y p n N w ask j J := by
  obtain ⟨a,s,m,b,c,d,e,f,g,r⟩:=h.hard
  have le := Nat.le_trans h.limits.left (Nat.le_of_lt h.limits.low)
  have eq: y.index J=s:=(keep _ a).trans d
  have u: y.index s=(w.link j).1:=(keep _ b).trans e
  have v: y.index (s+1)=(w.link j).2:=(keep _ (by omega)).trans f
  have t: y.index (s+3)=m:=(keep _ (by omega)).trans g
  have q : ∀i,i<n→y.index (m+i)=(w.sets j i).toNat:=fun i l=>(keep _ (by omega)).trans (r i l)
  exact ⟨h.limits,⟨by omega,s,m,by omega,by omega,eq,u,v,t,q⟩,h.tag.copy keep,a,s,m,b,c,eq,u,v,t,q⟩

theorem qualifyRun (sc:Scalars P) (u:Input F P) (d : Bitmap x n p L)
    (h : Tag x p n N w ask j (x.index 35)) :
    ∃y,Runs sc u qualify x y (20+(if ask j then 19*N+23 else 0)) ∧ Effect x y p n N ∧
      ∀i,i<N→(y.index (p+i)≠0 ↔ x.index (p+i)≠0 ∨
        ask j=true ∧ L.any (w.sets j)=true ∧ endpoint w j i) := by
  have lo:=d.low
  obtain ⟨v,r,e,test⟩:=routeRun sc u lo h.tag
  have preserve : Effect x v p n N:=⟨e.vals,e.field,e.res,fun _ _ _=>e.same _ (by omega)⟩
  by_cases hot : ask j=true
  · rw [ite_eq_left hot]
    have c : Card v n p w j (v.index 35):=by
      rw [e.same 35 (by decide)];exact h.card.copy (fun _ _=>e.same _ (by omega))
    obtain ⟨y,s,g,t⟩:=paintRun sc u (preserve.hold d) h.limits c
    refine ⟨y,?_,preserve.trans g,?_⟩
    · by_cases first:v.index 14=v.index 15
      · exact (r.seq (Runs.eq first s _)).mono (by omega)
      have second:= (test.mp hot).resolve_left first
      exact (r.seq (Runs.ne first (Runs.eq second s _) _)).mono (by omega)
    intro i m
    rw [t i m,e.same (p+i) (by omega),and_iff_right hot]
  rw [ite_eq_right hot]
  have l : v.index 14≠v.index 15:=fun e=>hot (test.mpr (.inl e))
  have a : v.index 14≠v.index 16:=fun e=>hot (test.mpr (.inr e))
  refine ⟨_,(r.seq (Runs.ne l (Runs.ne a (Runs.skip _ _ _) _) _)).mono (by omega),preserve,?_⟩
  intro i _
  rw [e.same (p+i) (by omega),or_iff_left (fun e=>hot e.1)]

structure Spread (x y : Ctrl F P) (p n N : Nat) : Prop where
  vals : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  keep : ∀i,i<11∨36≤i→i<p+n∨p+N≤i→y.index i=x.index i

theorem Spread.hold (h : Spread x y p n N) (d : Bitmap x n p L) : Bitmap y n p L := by
  have l:=d.low
  exact ⟨l,(h.keep _ (by decide) (by omega)).trans d.base,
    (h.keep _ (by decide) (by omega)).trans d.endAt,(h.keep _ (by decide) (by omega)).trans d.zero,
    fun i m=>by rw [h.keep _ (by omega) (by omega)]; exact d.bits _ m,d.support⟩

theorem Spread.trans (h : Spread x y p n N) (f : Spread y z p n N) : Spread x z p n N :=
  ⟨f.vals.trans h.vals,f.field.trans h.field,f.res.trans h.res,
    fun i a b=>(f.keep i a b).trans (h.keep i a b)⟩

theorem pushRun (sc:Scalars P) (u:Input F P) (d : Bitmap x n p L)
    (h : Tag x p n N w ask j (x.index 35)) :
    ∃y,Runs sc u linkPush x y (24+(if ask j then 19*N+23 else 0)) ∧ Spread x y p n N ∧
      y.index 35=x.index 35+4 ∧
      ∀i,i<N→(y.index (p+i)≠0 ↔ x.index (p+i)≠0 ∨
        ask j=true ∧ L.any (w.sets j)=true ∧ endpoint w j i) := by
  have lo:=d.low
  obtain ⟨v,r,e,b⟩:=qualifyRun sc u d h
  have keep : Quiet v (after sc v jump4) 35 36 := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i m
    simp only [jump4,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨_,(r.seq (straight sc u v jump4)).mono ?_,
    ⟨keep.vals.trans e.vals,keep.field.trans e.field,keep.res.trans e.res,
      fun _ a l=>(keep.same _ (by omega)).trans (e.keep _ (by omega) l)⟩,
    congrArg (·+4) (e.base lo 35 (by decide) (by decide)),?_⟩
  · simp only [jump4,List.length_cons,List.length_nil];omega
  intro i m;rw [keep.same _ (by omega),b i m]

#print axioms pushRun
end Bit
end PortEpoch.Physical.Reader
