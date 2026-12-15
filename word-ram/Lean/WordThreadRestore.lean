import WordThreadRead

/-! Save and restore the field tape's fixed registers around an actual
Gram query.  The two query operands in 20/21 survive all five copies.
No part of the high frame is written by this code. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind Threaded
open StencilQuiet (Fixed)
open RollCode (Tape pack)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {F P : Type} [Field F] [DecidableEq F]
  {b f pc n t i j w l : Nat} {C : Codec F f} {x : Ctrl F P} {X : Tape F}
  {σ τ : State b f} {H : File b} {prog : List Code} {I : InputROM b f}

/-- The suffix [t,7) is overwritten by the lookup; the prefix [2,t)
is back in place. Scratch slots 10..14 hold the five saved values. -/
structure Saved (C : Codec F f) (x : Ctrl F P) (X : Tape F) (σ : State b f) (n t : Nat) : Prop where
  fixed : ∀ i, Small b i → Fixed i → (i<t ∨ 7≤i) → index σ i = X.ix i
  data : σ.data = fun a => C.enc (X.mem a.val)
  out : σ.out = x.result.map (row b)
  low : ∀ i < 27, (i<t ∨ 7≤i) → index σ i ≤ n
  saved : ∀ i, t ≤ i → i < 7 → index σ (i+8) = X.ix i

theorem Saved.display (d : Saved C x X σ n 7) : Display C x X σ n :=
  ⟨fun i si fi => d.fixed i si fi (by omega),d.data,d.out,fun i hi => d.low i hi (by omega)⟩

theorem Saved.kept (d : Saved C x X σ n 2) (small : Small b 26)
    (k : Keep σ τ) : Saved C x X τ n 2 := by
  refine ⟨?_,k.field.trans d.data,k.out.trans d.out,?_,?_⟩
  · intro i si fi ok
    rw [k.cells i si (by omega) (by omega)]
    exact d.fixed i si fi ok
  · intro i hi ok
    rw [k.cells i (small.down (by omega)) (by omega) (by omega)]
    exact d.low i hi ok
  intro i hi li
  rw [k.cells (i+8) (small.down (by omega)) (by omega) (by omega)]
  exact d.saved i hi li

theorem Saved.scratch (d : Saved C x X σ n 2) (small : Small b 26)
    (target : j=4 ∨ j=7 ∨ j=20 ∨ j=21) (bound : 7≤j → w≤n) :
    Saved C x X (Probe.set σ j w) n 2 := by
  have sj := small.down (show j≤26 by omega)
  refine ⟨?_,d.data,d.out,?_,?_⟩
  · intro i si fi ok
    unfold Fixed at fi
    rw [set_index si sj (by omega)]
    exact d.fixed i si fi ok
  · intro i hi ok
    by_cases e : i=j
    · subst i
      simp only [index,Probe.set,si,socket,ParityMachine.put]
      exact Nat.le_trans (Nat.mod_le ..) (bound (by omega))
    rw [set_index (small.down (by omega)) sj e]
    exact d.low i hi ok
  intro i hi li
  rw [set_index (small.down (by omega)) sj (by omega)]
  exact d.saved i hi li

def copy (σ : State b f) (t : Nat) := Probe.set σ t (index σ (t+8))

theorem Saved.copied (d : Saved C x X σ n t) (small : Small b 26) (l : 2≤t) (r : t<7) :
    Saved C x X (copy σ t) n (t+1) := by
  have st := small.down (show t≤26 by omega)
  have e : index (copy σ t) t = index σ (t+8) :=
    set_ok (show Small b (index σ (t+8)) from (slot σ _).isLt)
  refine ⟨?_,d.data,d.out,?_,?_⟩
  · intro i si fi ok
    by_cases h : i=t
    · subst i;exact e.trans (d.saved t (Nat.le_refl _) r)
    rw [copy,set_index si st h]
    exact d.fixed i si fi (by omega)
  · intro i hi ok
    by_cases h : i=t
    · subst i;rw [e];exact d.low _ (by omega) (by omega)
    rw [copy,set_index (small.down (by omega)) st h]
    exact d.low _ hi (by omega)
  intro i hi li
  rw [copy,set_index (small.down (by omega)) st (by omega)]
  exact d.saved i (by omega) li

def restore : List Code :=
  [.ordinary (.mov (.reg 2) (.reg 10)),
   .ordinary (.mov (.reg 3) (.reg 11)),
   .ordinary (.mov (.reg 4) (.reg 12)),
   .ordinary (.mov (.reg 5) (.reg 13)),
   .ordinary (.mov (.reg 6) (.reg 14))]

theorem back (L : Lines b pc restore prog) (small : Small b 26)
    (d : Saved C x X σ n 2) (pos : σ.pc.val=pc) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 5 ∧ τ.pc.val=pc+5 ∧ Display C x X τ n ∧
      index τ 20=index σ 20 ∧ index τ 21=index σ 21 := by
  have cap : Small b (pc+5) := L.cap
  have aux (r : Nat) (h : r<5) : ∀ ρ : State b f, Saved C x X ρ n (r+2) → ρ.pc.val=pc+r →
      ∃ τ, Tick C I prog ⟨ρ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Saved C x X τ n (r+3) ∧
        τ.pc.val=pc+(r+1) ∧ index τ 20=index ρ 20 ∧ index τ 21=index ρ 21 := by
    intro ρ saved pos'
    have atOp : restore.getD r (.ordinary .abort) =
        .ordinary (.mov (.reg (r+2)) (.reg (r+2+8))) := by
      have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> rfl
    refine ⟨copy ρ (r+2),L.issue h pos' atOp rfl,saved.copied small (by omega) (by omega),?_,
      set_index (small.down (by omega)) (small.down (by omega)) (by omega),
      set_index (small.down (by omega)) (small.down (by omega)) (by omega)⟩
    rw [←Nat.add_assoc]
    exact setpc pos' (cap.down (by omega))
  obtain ⟨_,a₀,d₁,p₁,u₀,v₀⟩ := aux 0 (by decide) σ d pos
  obtain ⟨_,a₁,d₂,p₂,u₁,v₁⟩ := aux 1 (by decide) _ d₁ p₁
  obtain ⟨_,a₂,d₃,p₃,u₂,v₂⟩ := aux 2 (by decide) _ d₂ p₂
  obtain ⟨_,a₃,d₄,p₄,u₃,v₃⟩ := aux 3 (by decide) _ d₃ p₃
  obtain ⟨τ,a₄,d₅,p₅,u₄,v₄⟩ := aux 4 (by decide) _ d₄ p₄
  exact ⟨τ,.more a₀ (.more a₁ (.more a₂ (.more a₃ (.one a₄)))),p₅,d₅.display,
    (((u₄.trans u₃).trans u₂).trans u₁).trans u₀,(((v₄.trans v₃).trans v₂).trans v₁).trans v₀⟩


def save : List Code :=
  [.ordinary (.mov (.reg 10) (.reg 2)),
   .ordinary (.mov (.reg 11) (.reg 3)),
   .ordinary (.mov (.reg 12) (.reg 4)),
   .ordinary (.mov (.reg 13) (.reg 5)),
   .ordinary (.mov (.reg 14) (.reg 6))]

theorem stash (L : Lines b pc save prog) (small : Small b 26)
    (d : Display C x X σ n) (pos : σ.pc.val=pc) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 5 ∧ τ.pc.val=pc+5 ∧ Saved C x X τ n 2 ∧
      ∀ i, Small b i → (i<10 ∨ 14<i) → index τ i=index σ i := by
  have cap : Small b (pc+5) := L.cap
  let prior (ρ : State b f) (r : Nat) :=
    (∀ i, 2≤i → i<r+2 → index ρ (i+8)=X.ix i) ∧
    (∀ i, Small b i → (i<10 ∨ 14<i) → index ρ i=index σ i)
  have aux (r : Nat) (h : r<5) : ∀ ρ : State b f, Display C x X ρ n → prior ρ r → ρ.pc.val=pc+r →
      ∃ τ, Tick C I prog ⟨ρ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Display C x X τ n ∧ prior τ (r+1) ∧
        τ.pc.val=pc+(r+1) := by
    intro ρ display pr pos'
    have atOp : save.getD r (.ordinary .abort) =
        .ordinary (.mov (.reg (r+2+8)) (.reg (r+2))) := by
      have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> rfl
    let τ := Probe.set ρ (r+2+8) (index ρ (r+2))
    have sk := small.down (show r+2+8≤26 by omega)
    have now : index τ (r+2+8)=index ρ (r+2) :=
      set_ok (show Small b (index ρ (r+2)) from (slot ρ _).isLt)
    refine ⟨τ,L.issue h pos' atOp rfl,⟨?_,display.data,display.out,?_⟩,⟨?_,?_⟩,?_⟩
    · intro i si fi
      unfold Fixed at fi
      rw [show index τ i=index ρ i from set_index si sk (by omega)]
      exact display.fixed _ si fi
    · intro i hi
      by_cases m : i=r+2+8
      · rw [m,now];exact display.low _ (by omega)
      rw [show index τ i=index ρ i from set_index (small.down (by omega)) sk m]
      exact display.low i hi
    · intro i hi li
      by_cases m : i=r+2
      · rw [m,now];exact display.fixed _ (small.down (by omega)) (by unfold Fixed;omega)
      rw [show index τ (i+8)=index ρ (i+8) from set_index (small.down (by omega)) sk (by omega)]
      exact pr.1 i hi (by omega)
    · intro i si hi
      rw [show index τ i=index ρ i from set_index si sk (by omega)]
      exact pr.2 i si hi
    rw [←Nat.add_assoc]
    exact setpc pos' (cap.down (by omega))
  obtain ⟨_,a₀,d₁,q₁,p₁⟩ := aux 0 (by decide) σ d ⟨by intro i hi li;omega,fun _ _ _ => rfl⟩ pos
  obtain ⟨_,a₁,d₂,q₂,p₂⟩ := aux 1 (by decide) _ d₁ q₁ p₁
  obtain ⟨_,a₂,d₃,q₃,p₃⟩ := aux 2 (by decide) _ d₂ q₂ p₂
  obtain ⟨_,a₃,d₄,q₄,p₄⟩ := aux 3 (by decide) _ d₃ q₃ p₃
  obtain ⟨τ,a₄,d₅,q₅,p₅⟩ := aux 4 (by decide) _ d₄ q₄ p₄
  exact ⟨τ,.more a₀ (.more a₁ (.more a₂ (.more a₃ (.one a₄)))),p₅,
    ⟨fun i si fi _ => d₅.fixed i si fi,d₅.data,d₅.out,fun i hi _ => d₅.low i hi,q₅.1⟩,q₅.2⟩

#print axioms back
#print axioms stash
end WordRAM.Native.Consult
