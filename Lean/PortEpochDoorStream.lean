import PortEpochDoorPunch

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

variable {ask : Nat→Bool}

def Tallied (x:Ctrl F P) (p N : Nat) (w:Books P) (ask:Nat→Bool) (ks:List Nat) (V:Nat) (f:Nat→Nat) :=
  ∀i (lt:i<ks.length),
    Label x p N w ks[i] (x.index 35+4*i) (ask ks[i]) ∧
      x.index (x.index 35+4*i)=priceAt V f ks[i]

theorem Printed.follow (h : Printed x y L) (e : Printed y z M)
    (lo : 128≤x.index 24) (small : L.length≤1) :
    Printed x z (L++M) := by
  have q:=h.next
  have t:=e.next
  refine ⟨e.val.trans h.val,e.field.trans h.field,e.res.trans h.res,
    by rw [t,q,List.length_append,Nat.add_assoc],?_,?_⟩
  · have hd:=h.data
    have tl:=e.data
    match L with
    | [] => rw [q] at tl;exact tl
    | i::is =>
      rw [List.length_cons] at small
      have eq : is=[]:=List.eq_nil_of_length_eq_zero (by omega)
      subst is
      have g : y.index 24=x.index 24+1:=q
      rw [g] at tl
      exact ⟨(e.keep _ (by omega) (by omega)).trans hd.1,tl⟩
  intro i hi out
  exact (e.keep i hi (by omega)).trans (h.keep i hi (by omega))

theorem pulsePrint (sc:Scalars P) (u:Input F P) (lo:128≤p)
    (h : Label x p N w j (x.index 35) (ask j))
    (ptr:x.index (x.index 35)=S) (safe:128≤x.index 24) :
    ∃ y,Runs sc u (pointerIf ;;ₚ tick4) x y 27 ∧ Printed x y (if ask j then [S] else []) ∧
      y.index 35=x.index 35+4 := by
  obtain ⟨z,r,b,hz⟩:=pointerRun sc u lo h ptr safe
  let op : List Atom:=[.inc 35,.inc 35,.inc 35,.inc 35]
  let y:=after sc z op
  have l : Quiet z y 35 36 := qblock sc z op (by decide)
  have same:=l.same 24 (by decide)
  have eq : y.index 35=z.index 35+4:=rfl
  refine ⟨_,r.seq (straight sc u z op),⟨l.vals.trans b.val,l.field.trans b.field,l.res.trans b.res,
    same.trans b.next,?_,fun i h out => (l.same _ (by omega)).trans (b.keep _ h (by rw [←same];exact out))⟩,
    by rw [eq,hz]⟩
  have m:=b.data
  by_cases hit:ask j=true
  · rw [ite_eq_left hit] at m ⊢
    exact ⟨(l.same _ (by omega)).trans m.1,trivial⟩
  rw [ite_eq_right hit];trivial

theorem pickAllRun (sc:Scalars P) (u:Input F P) (lo:128≤p)
    (h : Tallied x p N w ask ks V f)
    (safe : p≤x.index 24) (room:x.index 24+ks.length≤p+N)
    (stop:x.index 46=x.index 35+4*ks.length) :
    ∃y,Runs sc u pickAll x y (29*ks.length+1) ∧
      Printed x y ((ks.filter ask).map (priceAt V f)) := by
  induction ks generalizing x with
  | nil =>
    have lt:test x (.le 46 35):=by rw [test,stop,List.length_nil];omega
    exact ⟨_,Runs.stop _ _ lt _,⟨rfl,rfl,rfl,rfl,trivial,fun _ _ _=>rfl⟩⟩
  | cons j ks ih =>
    rw [List.length_cons] at room stop ⊢
    have go:¬test x (.le 46 35):=by rw [test,stop];omega
    obtain ⟨z,r,b,e⟩:=pulsePrint sc u (j:=j) (ask:=ask) lo
      (h 0 (by simp)).1 (show x.index (x.index 35)=priceAt V f j from (h 0 (by simp)).2) (by omega)
    have sub:(if ask j then [priceAt V f j] else []).length≤1:=by split<;>simp
    have next:=b.next
    have tail:Tallied z p N w ask ks V f := by
      intro i lt
      obtain ⟨l,v⟩:=h (i+1) (by rw [List.length_cons];omega)
      rw [List.getElem_cons_succ,show x.index 35+4*(i+1)=z.index 35+4*i by omega] at l v
      exact ⟨l.copy (fun i h=>b.keep _ (by omega) (by omega)),
        (b.keep _ (by have:=l.bound;omega) (by have:=l.bound;omega)).trans v⟩
    obtain ⟨y,t,g⟩:=ih tail (by omega) (by omega)
      (by rw [b.keep _ (by decide) (by omega)];omega)
    refine ⟨_,(Runs.again go r t).mono (by omega),?_⟩
    have combined:=b.follow g (by omega) sub
    rw [List.filter_cons]
    by_cases hit:ask j=true
    · rw [ite_eq_left hit] at combined ⊢; exact combined
    rw [ite_eq_right hit] at combined ⊢; exact combined

#print axioms pickAllRun
end Bit
end PortEpoch.Physical.Reader
