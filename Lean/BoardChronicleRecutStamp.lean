import BoardChronicleStamp
import PortChartRecutIssued
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (latch)
open PortChart.Exit.Chronicle (Patch)
open PortBill (physical)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval Op)
open PortPrefix (Book Extends)
open PortClip (append)
open PortPulseRetire (ops retired)
open PortChart.Exit.Sweeper.Evict (Trace)
open PortPivotBook (held)
open Door (Stamp)
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline Cutout)
open ParityUnits (Units)
open FiveStoreLayout (record empty)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {n R r k i j p q : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {c:Cutout} {xs:List Nat}
  {X:Frontline F P} {b:Units X.desk.s.g Nat} {rr:Roster} {V : Book F P}

def stage (V:Book F P) (s:Store F) (a d:Desk F P) (c:Cutout) (k r:Nat) :=
  match a.s.before c with
  | none => V
  | some p => append V (operation s a d c k p) r

def note (V:Book F P) (n:Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k r q:Nat) :=
  retired (stage V s a d c k r) (observed d ds c (physical n)) q

def layers (n:Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k:Nat) : List (Op F) :=
  ((a.s.before c).toList.map (operation s a d c k)) ++ ops F (observed d ds c (physical n))

theorem recorded (V:Book F P) (n:Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k r q:Nat) :
    (note V n s a d ds c k r q).log.edits = V.log.edits ++ layers n s a d ds c k := by
  unfold note retired stage layers
  cases a.s.before c <;>simp only [append,Option.toList,List.map,List.nil_append,List.append_assoc]

theorem paidLayers (n:Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k:Nat) :
    Patch (1 + 2*(c.keys a.s.g.block).length) 0 (layers n s a d ds c k) := by
  have h:Patch 1 0 ((a.s.before c).toList.map (operation s a d c k)) := by
    cases a.s.before c
    · exact ⟨Nat.zero_le _,Nat.le_refl _,rfl⟩
    exact ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  have g:=h.concat (Patch.retire (observed d ds c (physical n)))
  exact ⟨Nat.le_trans g.amount (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (rebate a d ds c (physical n))) _),g.graft,g.routine⟩

theorem noteExt (V:Book F P) (n:Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k r q:Nat) :
    Extends V (note V n s a d ds c k r q) := by
  refine ⟨?_,⟨_,(recorded V n s a d ds c k r q).symm⟩,?_,?_,?_⟩ <;>
    unfold note retired stage <;>cases a.s.before c <;> first | rfl | exact List.prefix_refl _

theorem used.receipt (h:used n a d c k s s₁ r) (p:held n V s) :
    held n (stage V s a d c k r) s₁ := by
  rcases h with ⟨eq,rfl,rfl⟩|⟨v,eq,act⟩
  · unfold stage;rw [eq];exact p
  unfold stage;rw [eq];exact (PortClip.receipt p act).2

theorem stageClaims (V:Book F P) (s:Store F) (a d:Desk F P) (c:Cutout) (k r:Nat) :
    (stage V s a d c k r).log.edits.foldl record empty=V.log.edits.foldl record empty := by
  unfold stage
  cases a.s.before c
  · rfl
  simp only [append,List.foldl_append]
  rfl

theorem Issued.stamp (iss:Issued t u R X.desk d X.mark ds c k x y s s₁ s₂ rr xs r q)
    (o:Bundle X.desk d X.mark ds b i j c)
    (bd:∀i∈X.desk.shelf.axes,i<physical u.n)
    (fresh:X.desk.shelf.Fresh (X.desk.tag c (2*k) (2*k+1)))
    (plan:X.desk.s.Plan c (2*k) (2*k+1))
    (p:Stamp u X V s (k::xs)) :
    Stamp u (latch X c (2*k) (2*k+1))
      (note V u.n s X.desk d ds c k r q) s₂ xs := by
  have final:=PortChart.Exit.Sweeper.Evict.split iss.stable
  refine ⟨(PortPulseRetire.actual iss.trace (iss.act.receipt p.stored)).1,⟨iss.real,final.2⟩,
    final.1,?_,iss.vac⟩
  unfold note retired
  simp only [List.foldl_append,stageClaims]
  exact o.claims bd fresh plan p.claims

#print axioms paidLayers
#print axioms noteExt
#print axioms Issued.stamp
end PortEpoch.Physical.Recut
