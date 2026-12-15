import WordFieldContactMaskTape
import WordGaugeBitmapFresh

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native ParityCode ForestLine.Executable
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Reach contactAt)
open WordRAM.Native.Low32
open WordRAM.Native.Low32.Chrono
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Plan Found aliasE src)
open WordRAM.Native.Low32.Flat (fromCut)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Fresh (endpointEq projected)
local notation "chosenEnd" => WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Fresh.endpoint
open PortBill (physical)
open WordWide (lit)

open ParityPeelPass (Gate)
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

def rowE := Expr.add (aliasE false) (.reg .scale)
def colE := Expr.add (aliasE true) (.reg .scale)
def keyE := Ingest.addr .outer 5
def zoneE := Expr.load .gram (lit 7) keyE (.load .gram (lit 31) (lit 6) rowE)
def tipE := Expr.test zoneE colE rowE
def budE := Expr.test zoneE rowE colE
def maskE := Expr.load .gram (lit 7) keyE (CopyMap.mapVal .inner)
def modeE := Expr.test zoneE (.reg .labels) .zero

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b j : Nat}
  {h : Mem b} {ρ : Env b} {T : TensorBlocks.Table}

local notation "CCount" => WordRAM.Native.Low32.Chrono.Tint.Archive.count

theorem readKeys (p : Plan ρ c) (which : atReg ρ .outer j) (hj : j<CCount c)
    (fd : Found h c) : ∃n, Eval h ρ keyE (fromCut c j) n ∧ n≤40 := by
  have q := Ingest.addrAt (h:=h) p.toConst _ which (p.cuts.small.down hj) 5 (by decide)
  rw [fd.key _ hj] at q
  exact ⟨_,q,by decide⟩

theorem rawPair (p : Plan ρ c) (which : atReg ρ .outer j) (hj : j<CCount c)
    (fd : Found h c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x) :
    let g:=(src c).board.active (fromCut c j)
    (∃a,Eval h ρ rowE g.row a ∧ a≤300 ∧ g.row<physical u.n) ∧
    (∃a,Eval h ρ colE g.col a ∧ a≤300 ∧ g.col<physical u.n) := by
  intro g
  have one (col : Bool) : ∃a,
      Eval h ρ (.add (aliasE (!col)) (.reg .scale)) (chosenEnd c col j) a ∧
        a≤300 ∧ chosenEnd c col j<physical u.n := by
    have l := Alumni.high (c:=c) legal re (mi:=show Alumni.side c j (!col)<Archive.size c from by
      change PortController.span u+2*j+(!col).toNat < PortController.span u+2*CCount c
      have small : (!col).toNat≤1 := by cases col <;> decide
      omega)
    obtain ⟨a,e,fee⟩ := p.link which hj fd legal re (!col)
    have fit : Fits b ((chosenEnd c col j : Nat):Int) := nat_fits (p.wide.down (by exact Nat.le_of_lt l))
    have eq : (Ingest.dir (WordRAM.Native.Low32.Flat.fromAxis c (Alumni.side c j (!col))):Int)+ -1 =
      (chosenEnd c col j:Int) := by unfold Ingest.dir WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Fresh.endpoint;omega
    have ee := Eval.add e (var_read p.neg) (eq.symm ▸ fit)
    rw [eq] at ee
    have bound (e : Bool) : load (aliasE (!e))+2≤300 := by cases e <;> decide
    exact ⟨_,ee,by have h := bound col;omega,l⟩
  refine ⟨?_,?_⟩
  · have q:=one true
    rw [endpointEq hj true] at q
    exact q
  have q:=one false
  rw [endpointEq hj false] at q
  exact q

theorem archiveWords (p : Plan ρ c) (which : atReg ρ .outer j) (hj : j<CCount c)
    (fd : Found h c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (copies : ∀i<physical u.n,get h .gram 31 CopyMap.slot i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (bounded : ∀i<physical u.n,(src c).ledger.copied (src c).front.desk.vacant i<physical u.n)
    (membership : ∀i<physical u.n, get h .gram 7 (fromCut c j) (i+1)=
      FlagBank.bit ((src c).ledger.sets (fromCut c j) i))
    (zone : ∀i,ParityPeelPass.inside ((src c).board.active (fromCut c j)) i ↔
      (src c).ledger.zones (src c).front.desk.vacant (fromCut c j) i=true) :
    let g:=(src c).board.active (fromCut c j)
    (∃n,Eval h ρ tipE (PortTwin.tip g) n ∧ n≤800) ∧
    (∃n,Eval h ρ budE (PortTwin.bud g) n ∧ n≤800) ∧
    (∃n,Eval h ρ modeE ((!g.tipRow).toNat) n ∧ n≤500) := by
  let g:=(src c).board.active (fromCut c j)
  change (∃n,Eval h ρ tipE (PortTwin.tip g) n ∧ n≤800) ∧
    (∃n,Eval h ρ budE (PortTwin.bud g) n ∧ n≤800) ∧
    (∃n,Eval h ρ modeE ((!g.tipRow).toNat) n ∧ n≤500)
  have pair := rawPair p which hj fd legal re
  change (∃a,Eval h ρ rowE g.row a ∧ a≤300 ∧ g.row<physical u.n) ∧
    (∃a,Eval h ρ colE g.col a ∧ a≤300 ∧ g.col<physical u.n) at pair
  obtain ⟨⟨r,rwrd,rt,rz⟩,⟨l,cwrd,ct,cz⟩⟩:=pair
  obtain ⟨m,kwrd,kt⟩:=readKeys p which hj fd
  have cp := Eval.load (a:=.gram) (p.literal (h:=h) 31 (by decide)) (p.literal 6 (by decide)) rwrd
  change Eval h ρ _ (get h .gram 31 CopyMap.slot g.row) _ at cp
  rw [copies _ rz] at cp
  have b := Eval.load (a:=.gram) (p.literal (h:=h) 7 (by decide)) kwrd cp
  have rball := bounded _ rz
  rw [membership _ rball] at b
  have zone' : (src c).ledger.zones (src c).front.desk.vacant (fromCut c j) g.row=g.tipRow := by
    apply Bool.eq_iff_iff.mpr
    have v := zone g.row
    change g.mark g.row=g.tipRow ↔ _ at v
    rw [g.mr] at v
    exact v.symm.trans eq_comm
  change Eval h ρ zoneE (FlagBank.bit ((src c).ledger.zones (src c).front.desk.vacant (fromCut c j) g.row)) _ at b
  rw [zone'] at b
  cases approach : g.tipRow
  · have e : Eval h ρ zoneE 0 (1+2*Int.natAbs 7+m+(1+2*Int.natAbs 31+(1+2*Int.natAbs 6)+r+1)+1) := by
      simpa only [approach,FlagBank.bit,Bool.false_eq_true,ite_false] using b
    have a := Eval.yes (z:=rowE) e cwrd
    have d := Eval.yes (z:=colE) e rwrd
    have mode := Eval.yes (z:=Expr.zero) e (var_read p.one)
    exact ⟨⟨_,by simpa only [tipE,PortTwin.tip,approach,Bool.false_eq_true,ite_false] using a,by omega⟩,
      ⟨_,by simpa only [budE,PortTwin.bud,approach,Bool.false_eq_true,ite_false] using d,by omega⟩,
      ⟨_,by simpa only [modeE,approach,Bool.not_false,Bool.toNat_true,Int.natCast_one] using mode,by omega⟩⟩
  · have e : Eval h ρ zoneE 1 (1+2*Int.natAbs 7+m+(1+2*Int.natAbs 31+(1+2*Int.natAbs 6)+r+1)+1) := by
      simpa only [approach,FlagBank.bit,ite_true] using b
    have a := Eval.no (y:=colE) e (by decide) rwrd
    have d := Eval.no (y:=rowE) e (by decide) cwrd
    have mode := Eval.no (y:=Expr.reg .labels) e (by decide) zero_read
    exact ⟨⟨_,by simpa only [tipE,PortTwin.tip,approach,ite_true] using a,by omega⟩,
      ⟨_,by simpa only [budE,PortTwin.bud,approach,ite_true] using d,by omega⟩,
      ⟨_,by simpa only [modeE,approach,Bool.not_true,Bool.toNat_false,Int.natCast_zero] using mode,by omega⟩⟩

theorem maskFromArchive {Z : File b} (plan : Plan Z.env c) (which : atReg Z.env .outer j)
    (hj : j<CCount c) (fd : Found Z.main c)
    (copies : ∀i<physical u.n,get Z.main .gram 31 CopyMap.slot i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (bounded : ∀i<physical u.n,(src c).ledger.copied (src c).front.desk.vacant i<physical u.n)
    (membership : ∀i<physical u.n, get Z.main .gram 7 (fromCut c j) (i+1)=
      FlagBank.bit ((src c).ledger.sets (fromCut c j) i))
    (zone : ∀i,ParityPeelPass.inside ((src c).board.active (fromCut c j)) i ↔
      (src c).ledger.zones (src c).front.desk.vacant (fromCut c j) i=true) :
    DonorScan.Deck.Bits.Source (WordBootGate.save Z .hit 0) maskE (physical u.n) 150
      (fun i=>(PortTwin.inside ((src c).board.active (fromCut c j)) i).toNat) := by
  refine ⟨plan.neg,?_⟩
  intro i hi
  let ρ:=bind (WordBootGate.save Z .hit 0).env .inner i
  have p : Plan ρ c :=
    ⟨⟨plan.one,plan.neg,plan.space⟩,plan.size,plan.cuts,plan.wide⟩
  have tag : atReg ρ .outer j := which
  have pos : atReg ρ .inner i := one_bound (plan.wide.down (by omega))
  obtain ⟨k,ev,kf⟩ := readKeys (h:=Z.main) p tag hj fd
  have cp := Eval.load (a:=.gram) (p.literal (h:=Z.main) 31 (by decide)) (p.literal 6 (by decide)) (var_read pos)
  change Eval Z.main ρ _ (get Z.main .gram 31 CopyMap.slot i) _ at cp
  rw [copies _ hi] at cp
  have out := Eval.load (a:=.gram) (p.literal (h:=Z.main) 7 (by decide)) ev cp
  rw [membership _ (bounded _ hi)] at out
  let g := (src c).board.active (fromCut c j)
  have eq : (src c).ledger.zones (src c).front.desk.vacant (fromCut c j) i=PortTwin.inside g i :=
    Bool.eq_iff_iff.mpr ((zone i).symm.trans (PortTwin.inside_eq g i).symm)
  change Eval Z.main ρ maskE (FlagBank.bit ((src c).ledger.zones (src c).front.desk.vacant (fromCut c j) i)) _ at out
  have bb : FlagBank.bit (PortTwin.inside g i)=((PortTwin.inside g i).toNat:Int) := by
    cases PortTwin.inside g i <;> rfl
  rw [eq,bb] at out
  have fit : Small b (PortTwin.inside g i).toNat := plan.space.down (by cases PortTwin.inside g i <;> decide)
  refine ⟨_,out,?_,fit⟩
  change 15+k+(63+13+1+1)+1+13*(PortTwin.inside g i).toNat≤150
  have ht : (PortTwin.inside g i).toNat≤1 := by cases PortTwin.inside g i <;>decide
  omega

#print axioms maskFromArchive
#print axioms archiveWords
#print axioms rawPair
end WordRAM.FieldCPU.ContactSeed.CardWords
