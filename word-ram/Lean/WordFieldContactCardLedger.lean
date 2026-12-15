import WordFieldContactCardOnce
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open ParityCode ParityPeelPass
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

variable {F P : Type} {N M A E J R : Nat} {X Y : Ctrl F P} {g : Gate Nat}
  {gs ks : List (Gate Nat)}

structure Made (N M A E : Nat) (X : Ctrl F P) (J R : Nat) (g : Gate Nat) : Prop where
  form : PortTwin.Seed.Bare N M A E X g J
  polished : PortGauge.Polish.Card N M A X g J
  pointer : X.index (J+3)=R

def Deck (N M A E : Nat) (X : Ctrl F P) : Nat→Nat→List (Gate Nat)→Prop
  | _,_,[] => True
  | J,R,g::gs => Made N M A E X J R g ∧ Deck N M A E X (J+7) (R+N) gs

theorem Made.move (m : Made N M A E X J R g)
    (slots : ∀i,J≤i→i<J+7→Y.index i=X.index i)
    (bits : ∀i,R≤i→i<R+N→Y.index i=X.index i) :
    Made N M A E Y J R g := by
  have h : Y.index (J+3)=R := (slots _ (by omega) (by omega)).trans m.pointer
  have mask : ∀i<N,Y.index (Y.index (J+3)+i)=(PortTwin.inside g i).toNat := by
    intro i hi
    rw [h,bits _ (by omega) (by omega),←m.pointer]
    exact m.form.source _ hi
  have tl := (slots _ (by omega) (by omega)).trans m.form.tip
  have bd := (slots _ (by omega) (by omega)).trans m.form.bud
  have md := (slots _ (by omega) (by omega)).trans m.form.mode
  refine ⟨⟨m.form.low,m.form.room,m.form.high,tl,bd,md,?_,?_,mask,m.form.toRow,m.form.toCol⟩,
    ⟨m.polished.low,m.polished.high,tl,bd,md,?_,?_,mask,?_,m.polished.row,m.polished.column⟩,h⟩
  · rw [h,←m.pointer];exact m.form.first
  · rw [h,←m.pointer];exact m.form.last
  · rw [h,←m.pointer];exact m.polished.first
  · rw [h,←m.pointer];exact m.polished.last
  exact (slots _ (by omega) (by omega)).trans m.polished.scratch

theorem Deck.move (a : Deck N M A E X J R gs)
    (slots : ∀i,J≤i→i<J+7*gs.length→Y.index i=X.index i)
    (bits : ∀i,R≤i→i<R+N*gs.length→Y.index i=X.index i) :
    Deck N M A E Y J R gs := by
  induction gs generalizing J R with
  | nil => trivial
  | cons g gs ih =>
    simp only [List.length_cons,Nat.mul_succ] at slots bits
    exact ⟨a.1.move (fun i l r=>slots i l (by omega))
      (fun i l r=>bits i l (by omega)),
      ih a.2 (fun i l r=>slots i (by omega) (by omega)) (fun i l r=>bits i (by omega) (by omega))⟩

theorem Deck.combine :
    Deck N M A E X J R (gs++ks) ↔
      Deck N M A E X J R gs ∧ Deck N M A E X (J+7*gs.length) (R+N*gs.length) ks := by
  induction gs generalizing J R with
  | nil => simp [Deck]
  | cons p gs ih =>
    change (Made N M A E X J R p ∧ Deck N M A E X (J+7) (R+N) (gs++ks)) ↔ _
    rw [ih]
    simp only [List.length_cons,Nat.mul_succ]
    have hj : J+7+7*gs.length=J+(7*gs.length+7) := by omega
    have hr : R+N+N*gs.length=R+(N*gs.length+N) := by omega
    rw [hj,hr]
    change _ ↔ (Made N M A E X J R p ∧ Deck N M A E X (J+7) (R+N) gs) ∧ _
    exact and_assoc.symm

theorem Deck.blank (a : Deck N M A E X J R gs) :
    PortTwin.Seed.blanks N M A E X J gs := by
  induction gs generalizing J R with
  | nil => trivial
  | cons p ps ih => exact ⟨a.1.form,ih a.2⟩

theorem Deck.polished (a : Deck N M A E X J R gs) :
    PortGauge.Polish.list N M A X J gs := by
  induction gs generalizing J R with
  | nil => trivial
  | cons p ps ih => exact ⟨a.1.polished,ih a.2⟩

theorem Deck.ptrs (a : Deck N M A E X J R gs) {cs : List Nat} (same : cs.length=gs.length) :
    PortGauge.Trim.ptrs X N J R cs := by
  induction gs generalizing J R cs with
  | nil =>
    have eq : cs=[]:=List.length_eq_zero_iff.mp same
    subst cs;trivial
  | cons p ps ih =>
    cases cs with
    | nil => simp at same
    | cons c cs =>
      exact ⟨a.1.pointer,ih a.2 (by simpa using same)⟩

#print axioms Deck.move
#print axioms Deck.combine
#print axioms Deck.ptrs
end WordRAM.FieldCPU.ContactSeed.CardWords
