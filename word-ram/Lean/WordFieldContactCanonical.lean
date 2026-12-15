import WordFieldContactSupport
import WordFieldDonorRackDirect
import WordGaugeDeckBits

/-! Rebase the reached numerical contact shelf from dynamic physical
names to the canonical logical slots once. The next augmentation can
then use the exact legacy numeric contact ABI, without assuming that
the search's names were identity. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge
open WordAudit (sizes)
open PortBill (physical)
open WordRAM.Native.Low32.Chrono.Decode (Data)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open ContactPolish (indexClean)
open PortClip (Live)
open RollKernel (Recipe)
open ChartNative (code)
set_option maxRecDepth 8800
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {s : ForestLine.Executable.Frontline F P}
  {S : FiveStore.Store F} {X : Ctrl F P} {names : Nat→Nat} {b f top N n ret : Nat} {H : File b}

def axisMap (s : ForestLine.Executable.Frontline F P) (N : Nat) (names : Nat→Nat) (i : Nat) :=
  if i∈s.desk.shelf.axes then names i else N

def activeSlots (H : Mem b) (N : Nat) (s : ForestLine.Executable.Frontline F P) :=
  ∀i<N,get H .gram 8 0 i≠0 ↔ i∈s.desk.shelf.axes

def slotExpr := Expr.test (.load .gram (lit 8) .zero (.reg .inner))
  (.reg .terms) (.load .gram (lit 8) (lit 13) (.reg .inner))

theorem slotSource (env : Const H.env) (NAt : atReg H.env .terms N)
    (live : activeSlots H.main N s)
    (data : ∀i∈s.desk.shelf.axes,Data H.main s names i)
    (rel : WordField.Indexed s names top) (topFit : top≤N) :
    DonorScan.Deck.Bits.Source H slotExpr N (200+13*N) (axisMap s N names) := by
  refine ⟨env.neg,?_⟩
  intro i hi
  let η:=bind H.env .inner i
  have cfg : Const η := ⟨(WordBootGate.sameEnv H (by decide : Reg.labels ≠ Reg.inner) i).trans env.one,
    (WordBootGate.sameEnv H (by decide : Reg.scale ≠ Reg.inner) i).trans env.neg,env.space⟩
  have j : atReg η .inner i :=
    WordBootGate.ownEnv H .inner (nat_fits (NAt.small.down (Nat.le_of_lt hi)))
  have dim : atReg η .terms N := NAt
  have hit:=Eval.load (a:=.gram) (cfg.literal (h:=H.main) (8:Nat) (by decide))
    zero_read (var_read j)
  by_cases on:i∈s.desk.shelf.axes
  · have nz: get H.main .gram 8 0 i≠0 := (live i hi).mpr on
    have src := Eval.load (a:=.gram) (cfg.literal (h:=H.main) (8:Nat) (by decide))
      (cfg.literal (13:Nat) (by decide)) (var_read j)
    rw [(data i on).fwd] at src
    have val : names i≤N := Nat.le_trans (Nat.le_of_lt (rel.lt _ on)) topFit
    have pay := Nat.mul_le_mul_left 13 val
    rw [axisMap,ite_eq_left on]
    exact ⟨_,.no hit nz src,by omega,NAt.small.down val⟩
  have eq : get H.main .gram 8 0 i=0 := Decidable.byContradiction (fun h=>on ((live i hi).mp h))
  rw [eq] at hit
  rw [axisMap,ite_eq_right on]
  exact ⟨_,.yes hit (var_read dim),by omega,NAt.small⟩

theorem cellCanonical (m : WordField.Model s names top S) (fit : top≤N) (boxed : s.desk.shelf.Box) :
    ∀i j,Reroll.chart S N (axisMap s N names) (axisMap s N names) i j=s.desk.shelf.M i j := by
  intro i j
  unfold Reroll.chart Reroll.cell
  by_cases p:i∈s.desk.shelf.axes
  · by_cases q:j∈s.desk.shelf.axes
    · rw [axisMap,axisMap,ite_eq_left p,ite_eq_left q,ite_eq_left
        ⟨Nat.lt_of_lt_of_le (m.lt _ p) fit,Nat.lt_of_lt_of_le (m.lt _ q) fit⟩]
      exact (m.eq i p j q).symm
    have z : s.desk.shelf.M i j=0 := by
      by_contra nz
      exact q (List.mem_append_right _ (boxed _ _ nz).2)
    rw [axisMap,axisMap,ite_eq_left p,ite_eq_right q,ite_eq_right (by omega),z]
  have z : s.desk.shelf.M i j=0 := by
    by_contra nz
    exact p (List.mem_append_left _ (boxed _ _ nz).1)
  rw [show axisMap s N names i=N from ite_eq_right p,ite_eq_right (by omega),z]

theorem canonicalNative (sc : Scalars P) (t : TensorBlocks.Table) (C : Codec F f) (weights : Ix b→Word b)
    (front back : List Code) (live : Live t u S X) (m : WordField.Model s names top S)
    (fit : top≤physical u.n) (boxed : s.desk.shelf.Box)
    (maps : Reroll.Maps X (physical u.n) (axisMap s (physical u.n) names) (axisMap s (physical u.n) names))
    (pre : Start (code (Reroll.cmd t) front ret back) u (jump X front.length) n) (retOk : ret≤n)
    (room : Small b (n+Reroll.cost t u.n)) :
    ∃ y k,Run C ⟨image b C u,weights⟩ (code (Reroll.cmd t) front ret back)
        (state C H (jump X front.length)) (.step (state C H (jump y ret))) k ∧
      k≤Reroll.cost t u.n+1 ∧ Reroll.Rebuilt t u X y s.desk.shelf.M ∧
      Start (code (Reroll.cmd t) front ret back) u (jump y ret) (n+Reroll.cost t u.n) := by
  obtain ⟨y,run,repack⟩:=Reroll.run sc live maps (fun i _ j _=>cellCanonical m fit boxed i j)
  obtain ⟨k,fee,last,native⟩:=ChartNative.run C H weights front back ret _ (indexClean t) run pre room
  have grow (v : Nat) (hi : v≤n+k) : v≤n+Reroll.cost t u.n := by omega
  exact ⟨y,k+1,native,by omega,repack,⟨⟨by change ret≤_;omega,fun i=>grow _ (last.moves.2 i)⟩,
    grow _ last.prog,grow _ last.rows,grow _ last.pairs,grow _ last.columns⟩⟩

#print axioms slotSource
#print axioms canonicalNative
end WordRAM.FieldCPU.ContactSeed
