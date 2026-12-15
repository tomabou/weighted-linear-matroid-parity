import WordFieldUnified
import WordFieldIssued
import WordFieldProbeLoop
import WordCPULookup
/-! Fixed local invoice. Sender and release terms are the concrete
native probeDriver / issueDriver quotes. The clock term remains a
target host allowance, NOT a theorem that the clock host exists. -/
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads host : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}

theorem Driver.weaken {pre post : Machine b f→Prop}
    (d : Driver a C u weights prog pre S es j s reads host)
    (ok : ∀t,pre t→post t) :
    Driver a C u weights prog post S es j s reads host := by
  induction d with
  | done out yes => exact .done out (ok _ yes)
  | host part _ ih => exact .host part ih
  | consult site buf hi hj start space _ ih => exact .consult site buf hi hj start space ih
  | apply site buf cheap arg out start space _ ih =>
    exact .apply site buf cheap arg out start space ih
  | form site rank v model agree safe ready buf small hd hr pre smallPC out space _ ih =>
    exact .form site rank v model agree safe ready buf small hd hr pre smallPC out space ih
  | pad l h _ ih => exact .pad l h ih

namespace Fine

def missFee (u : Input F P) (R w : Nat) :=
  128*depth (6*grand u)*(128+387*R+77*w)

def sender (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (x : Sheet F P) (R w : Nat) :=
  (x.line.desk.domain .plus).length*Consult.rate a u (depth (6*grand u)) R w+8+
  ((x.line.desk.domain .idle).length*Consult.rate a u (depth (6*grand u)) R w+8)

def doors (u : Input F P) (x : Sheet F P) (r : WordAudit.Tick F P) (R w : Nat) :=
  (r.children.map (fun j=>WordAudit.Foreign.Select.due u x j R w)).sum

def schedule (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P)
    (x : Sheet F P) (inv : Invoice F P) (R w : Nat) :=
  sender a u x R w + doors u x inv.tick R w +
    128*grand u*missFee u R w*eventSlots inv

def quote (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (R w : Nat) :=
  6*grand u*Consult.rate a u (depth (6*grand u)) R w+16+
    (186*grand u+12+384*WordAudit.lane (grand u) R w)+128*grand u*missFee u R w

theorem debit (legal : u.Legal) (tr : Tracked u x D) (v : Ready sc u x)
    (a : Recipe .rect (2*k) (4*k+1)) (inv : Invoice F P) (R w : Nat) :
    schedule a u x inv R w ≤quote a u R w*eventSlots inv := by
  obtain ⟨_,active⟩:=tr
  have lim:= (v.state.bounded active).2
  have g:=(WordAudit.sizes legal).1
  have h : (x.line.desk.domain .plus).length + (x.line.desk.domain .idle).length≤6*grand u :=
    Nat.le_trans (Lookup.role_cost x.line.desk) lim
  let f:=Consult.rate a u (depth (6*grand u)) R w
  have sa : sender a u x R w ≤(6*grand u*f+16)*eventSlots inv := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0<eventSlots inv by unfold eventSlots;omega))
    have :=Nat.mul_le_mul_right f h
    rw [Nat.add_mul] at this
    change _*f+8+(_*f+8)≤_
    omega
  have ds : doors u x inv.tick R w ≤
      (186*grand u+12+384*WordAudit.lane (grand u) R w)*eventSlots inv := by
    rw [Nat.mul_comm]
    apply Nat.le_trans (WordAudit.sum_cap _ _ _ _) (Nat.mul_le_mul_right _ (show inv.tick.children.length≤eventSlots inv by unfold eventSlots;omega))
    intro i _
    unfold WordAudit.Foreign.Select.due
    exact Nat.add_le_add_left (WordAudit.Foreign.Notify.allowance g
      (Nat.le_trans (List.length_filter_le _ _) lim)) _
  rw [schedule,quote,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add sa ds) (Nat.le_refl _)

end Fine
#print axioms Fine.debit
#print axioms Driver.weaken
end WordRAM.FieldCPU
