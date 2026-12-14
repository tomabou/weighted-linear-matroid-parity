import PortEpochBand
/-! Descending writes, avoiding variable-address arithmetic even at
a negative cut with many visible real pairs. -/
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

variable {p₀ : P}
namespace Bit
open PortChart.Exit.Slice (reader)


structure Along (x y : Ctrl F P) (B T : Nat) : Prop extends Same x y where
  keep : ∀ i,i<23 ∨ i<30 ∧ 23<i ∨ 34≤i→i<B ∨ T≤i→y.index i=x.index i

theorem Along.diag (x : Ctrl F P) (B : Nat) : Along x x B B :=
  ⟨Same.refl _,fun _ _ _=>rfl⟩

theorem Along.lock (s : Along x y B T) (i : Nat) (lo : i<B) (tiny : i<23) :
    y.index i=x.index i:=s.keep _ (.inl tiny) (.inl lo)

theorem Along.combine (a : Along x y A T) (b : Along y z B A) (lo : B≤A) (hi : A≤T) :
    Along x z B T :=
  ⟨a.toSame.trans b.toSame,fun i e p=>(b.keep i e (by omega)).trans (a.keep i e (by omega))⟩

theorem same (a : Print x y [] 30 34) (T : Nat) : Along x y T T := by
  refine ⟨a.toSame,?_⟩
  intro i l b
  by_cases m:i=22
  · subst i;exact a.len
  exact a.keep _ m (by omega) (by omega) (by rw [a.endAt];simp;omega)

def store (n : Nat) : List Atom :=
  [.lit 31 n,.dec 23,.save 23 31,.dec 23,.save 23 31]

theorem storeRun (sc : Scalars P) (u : Input F P) (h : x.index 23=B+2) (lo : 128≤B)
    (v : Nat) :
    ∃ y, Runs sc u (block (store v)) x y 5 ∧ Along x y B (B+2) ∧
      y.index 23=B ∧ y.index B=v ∧ y.index (B+1)=v ∧
      y.value=x.value ∧ y.index 30=x.index 30 ∧ y.index 32=x.index 32 := by
  let a:=setI x 31 v
  let b:=setI a 23 (B+1)
  let c:=setI b (B+1) v
  let d:=setI c 23 B
  let e:=setI d B v
  have u₁ : a.index 23-1=B+1:=by rw [show a.index 23=x.index 23 from rfl,h];omega
  have u₂ : c.index 23-1=B:=by unfold c b;rw [set_ne _ _ (by omega),set_eq];omega
  have u₃ : d.index 31=v:=by
    unfold d c b a;rw [set_ne _ _ (by decide),set_ne _ _ (by omega),set_ne _ _ (by decide),set_eq]
  have actEq : after sc x (store v)=e := by
    change after sc (setI a 23 (a.index 23-1)) [.save 23 31,.dec 23,.save 23 31]=_
    rw [u₁]
    change after sc (setI b (B+1) v) [.dec 23,.save 23 31]=_
    change after sc (setI c 23 (c.index 23-1)) [.save 23 31]=_
    rw [u₂]
    change setI d B (d.index 31)=_
    rw [u₃]
  have keep (i : Nat) (f : i≠31) (g : i≠23) (outside : i<B ∨ B+2≤i) :
      e.index i=x.index i := by
    unfold e d c b a
    rw [set_ne _ _ (by omega),set_ne _ _ g,set_ne _ _ (by omega),set_ne _ _ g,set_ne _ _ f]
  refine ⟨e,actEq ▸ straight sc u x (store v),⟨⟨rfl,rfl,fun _ _=>rfl⟩,
    fun i l q=>keep i (by omega) (by omega) q⟩,?_,set_eq d B _,?_,rfl,
    keep _ (by decide) (by decide) (by omega),keep _ (by decide) (by decide) (by omega)⟩
  · unfold e d;rw [set_ne _ _ (by omega),set_eq]
  unfold e d c;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]

#print axioms storeRun
end Bit
end PortEpoch.Physical.Reader
