import WordBootWeightRun

/-! One signed word for the padding tariff, filled over exactly the
artificial ordinary lines, without reading a padded weight from input. -/
namespace WordBootPenalty
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (ownEnv sameEnv save)

def tariff : Expr := .add (.add (.reg .hit) (.reg .hit)) (.reg .outer)
def atSlot : Expr := .add (.reg .labels) (.reg .dig)
def fillOne : Cmd := .store .digit atSlot .zero .zero (.reg .old)
def fill : Cmd := .loop .dig (.reg .width) fillOne
def code : List Code := [.compute false .old tariff,.execute false fill]

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p : Nat} {ρ : Env b} {h : Mem b}

def filled (h target : Mem b) (base width : Nat) (z : Int) : Prop :=
  ∀ i, Small b i →
    get target .digit i 0 0 = if base≤i ∧ i<base+width then z else get h .digit i 0 0

theorem put_slot (old now : Mem b) {base width : Nat} {z : Int}
    (prev : filled old now base width z) (fit : Fits b z) :
    filled old (put now .digit (base+width) 0 0 z) base (width+1) z := by
  intro i hi
  rw [read_put _ _ _ hi small_zero small_zero (base+width) 0 0 fit]
  simp only [true_and,and_true]
  by_cases e : i=base+width
  · subst i; simp
  · rw [ite_eq_right e,prev i hi]
    by_cases al : base≤i ∧ i<base+width
    · rw [ite_eq_left al,ite_eq_left (by omega : base≤i ∧ i<base+(width+1))]
    · rw [ite_eq_right al,ite_eq_right (by omega : ¬(base≤i ∧ i<base+(width+1)))]

theorem body {base j : Nat} {z : Int}
    (label : atReg ρ .labels base) (index : atReg ρ .dig j)
    (value : atReg ρ .old z) (fit : Small b (base+j)) :
    Exec h ρ fillOne (put h .digit (base+j) 0 0 z) 7 := by
  have adr : Eval h ρ atSlot ((base+j : Nat) : Int) 3 := by
    rw [Nat.cast_add]
    exact .add (var_read label) (var_read index) (by rw [←Nat.cast_add]; exact nat_fits fit)
  exact .store adr zero_read zero_read (var_read value)

theorem steps {base width : Nat} {z : Int}
    (label : atReg ρ .labels base) (value : atReg ρ .old z)
    (safe : Small b (base+width)) :
    ∃ q, Steps h ρ .dig fillOne width q (1+10*width) ∧ filled h q base width z := by
  induction width with
  | zero =>
    refine ⟨h,.start,?_⟩
    intro i hi
    rw [ite_eq_right (by omega : ¬(base≤i ∧ i<base+0))]
  | succ n ih =>
    obtain ⟨q,run,prior⟩ := ih (safe.down (by omega))
    have idxFit : Small b n := safe.down (by omega)
    have plusFit : Small b (base+n) := safe.down (by omega)
    have l : atReg (WordRAM.bind ρ .dig n) .labels base := by
      unfold atReg
      rw [show (WordRAM.bind ρ .dig n) .labels = ρ .labels by rfl]
      exact label
    have z' : atReg (WordRAM.bind ρ .dig n) .old z := by exact value
    have i : atReg (WordRAM.bind ρ .dig n) .dig n := by
      unfold atReg
      simp [WordRAM.bind,WordRAM.decode (nat_fits idxFit)]
    have fit : Fits b z := value ▸ (ρ .old).property
    have last := body (h:=q) l i z' plusFit
    have r := Steps.step run idxFit last
    have fee : 1+10*n+7+3=1+10*(n+1) := by omega
    exact ⟨_,fee ▸ r,put_slot h q prior fit⟩

theorem prep_eval {mass : Nat} (a : atReg H.env .hit mass)
    (one : atReg H.env .outer 1) (room : Small b (2*mass+1)) :
    Eval H.main H.env tariff ((2*mass+1 : Nat) : Int) 5 := by
  have oneAdd : Fits b ((mass : Int)+mass) := by
    have r := nat_fits (room.down (show 2*mass≤2*mass+1 by omega))
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Int.two_mul] using r
  have all : Fits b ((mass : Int)+mass+1) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Int.two_mul] using nat_fits room
  have target : ((2*mass+1 : Nat) : Int)=(mass : Int)+mass+1 := by omega
  rw [target]
  exact .add (.add (var_read a) (var_read a) oneAdd) (var_read one) all

structure Placed (pr : List Code) (p : Nat) : Prop where
  init : pr.getD p (.ordinary .abort) = .compute false .old tariff
  store : pr.getD (p+1) (.ordinary .abort) = .execute false fill

theorem materialize (h : Placed pr p) (room : Small b (p+1)) {g m mass : Nat}
    (a : atReg H.env .hit mass) (one : atReg H.env .outer 1) (base : atReg H.env .labels g)
    (width : atReg H.env .width m) (wordRoom : Small b (2*mass+1)) (slotRoom : Small b (g+m)) :
    ∃ (T : File b) (fee : Nat), Run C I pr (atPC σ H p) (.step (atPC σ T (p+2))) fee ∧
      fee≤12+10*m ∧ filled H.main T.main g m (2*(mass : Int)+1) ∧ T.aux=H.aux ∧
      T.env=(save H .old ((2*mass+1 : Nat) : Int)).env := by
  let z := ((2*mass+1 : Nat) : Int)
  let G := save H .old z
  have exec1 := WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (room.down (show p≤p+1 by omega)) h.init (prep_eval a one wordRoom) (nat_fits wordRoom)
  have gb : atReg G.env .labels g :=
    (sameEnv _ (by decide : Reg.labels ≠ .old) _).trans base
  have gw : atReg G.env .width m :=
    (sameEnv _ (by decide : Reg.width ≠ .old) _).trans width
  have gp : atReg G.env .old z := ownEnv _ _ (nat_fits wordRoom)
  obtain ⟨A,run,f⟩ := steps (h:=G.main) gb gp slotRoom
  have cf : Exec G.main G.env fill A (4+10*m) := by
    have t : Exec G.main G.env fill A (1+(1+10*m)+2) := .loop (var_read gw) run
    rwa [show 1+(1+10*m)+2=4+10*m by omega] at t
  have exec2 : Tick C I pr (atPC σ G (p+1))
      (.step (atPC σ {G with main:=A} (p+2))) (5+10*m) := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ (p+1)) G (pr.getD (idx b (p+1)).val _) _ _
    rw [idx_eq room,h.store]
    have e : onward (go σ (p+1)) (G.save false A) =
        .step ⟨go σ (p+2),{G with main:=A}⟩ := by
      simp only [onward,next,go,File.save,idx_eq room]
      rfl
    rw [←e]
    have step := Do.execute (C:=C) (I:=I) (σ:=go σ (p+1)) (H:=G) (lane:=false) cf
    rwa [show 4+10*m+1=5+10*m by omega] at step
  have ez : z=2*(mass : Int)+1 := by unfold z; omega
  exact ⟨_,7+(5+10*m),.more exec1 (.one exec2),by omega,ez ▸ f,rfl,rfl⟩

#print axioms materialize
end WordBootPenalty
