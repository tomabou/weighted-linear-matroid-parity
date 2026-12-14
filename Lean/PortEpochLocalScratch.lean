import PortEpochScale
/-! Syntactic scratch check. It excludes stores and indirect destinations. -/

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

def valid (a b j : Nat) := decide (a≤j ∧ j<b ∧ j≠22 ∧ j≠23)
def inside (a b : Nat) : Atom→Bool
  | .lit d _ | .mov d _ | .inc d | .dec d | .get d _ => valid a b d
  | .addW (.reg i) _ _ | .subW (.reg i) _ _ | .half (.reg i) _ =>
    decide (10≤i ∧ i<15)
  | _ => false

theorem localI (x : Ctrl F P) (h : valid A B i=true) (k : Nat) :
    Print x (setI x i k) [] A B := by
  unfold valid at h
  simp only [decide_eq_true_eq] at h
  exact Print.empty ⟨rfl,rfl,fun _ _=>rfl⟩ (fun j e=>set_ne _ _ (by omega))

theorem localV (x : Ctrl F P) (h : 10≤i ∧ i<15) (p : P) :
    Print x (setV x i p) [] A B := by
  exact Print.empty ⟨rfl,rfl,fun j e=>ite_eq_right (show j≠i by omega)⟩ (fun _ _=>rfl)

theorem localStep (sc : Scalars P) (x : Ctrl F P) (a : Atom) (ok : inside A B a=true) :
    Print x (act sc x a) [] A B := by
  cases a with
  | addW d _ _ | subW d _ _ | half d _ =>
    cases d with
    | ptr _ => contradiction
    | reg i => exact localV x (i:=i) (of_decide_eq_true ok) _
  | _ =>
    first | exact localI _ ok _ | contradiction

theorem localsOnly (sc : Scalars P) (x : Ctrl F P) (aa : List Atom)
    (ok : aa.all (inside A B)=true) :
    Print x (after sc x aa) [] A B := by
  induction aa generalizing x with
  | nil => exact Print.refl _ _ _
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have h:=localStep sc x a ok.1
    have k:=ih (act sc x a) ok.2
    refine ⟨h.toSame.trans k.toSame,?_,True.intro,k.len.trans h.len,k.endAt.trans h.endAt⟩
    intro j e f m n
    have p:=h.endAt
    have q:=k.endAt
    simp only [List.length_nil,Nat.add_zero] at p q
    exact (k.keep _ e f m (by omega)).trans (h.keep _ e f m (by omega))

#print axioms localsOnly

end PortEpoch.Physical.Reader

