import WordCPUInvoice

/-! Aggregates one actual bytecode run per search phase, rather than
requiring that all local implementation paths use a common price function.
The contact receipt and next-phase representation may differ. -/
namespace WordRAM.Native
open Lean.Grind Ordinary ParityCode
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false

variable {F P : Type} {b f : Nat} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {T : TensorBlocks.Table} {C : Codec F f} {I : InputROM b f}
  {prog : List Code} {sc : Scalars P} {u : Input F P}
  {c : Cursor sc u} {ls : List (Invoice F P)} {js : List (List (Invoice F P))} {ans : Answer}
  {fee start : Nat}

structure PhaseProgram (T : TensorBlocks.Table) (C : Codec F f) (I : InputROM b f)
    (prog : List Code) (sc : Scalars P) (u : Input F P) (fee : Nat) where
  phaseIn : Sheet F P → Machine b f → Prop
  atContact : Cursor sc u → Machine b f → Prop
  bank : Sheet F P → Machine b f → Nat
  finishBank : Cursor sc u → Machine b f → Nat
  explore : ∀ {c : Cursor sc u} {ls : List (Invoice F P)},
    Enabled T sc u c.x → Phase c ls → ∀s,phaseIn c.x s →
    ∃ t p,Run C I prog s (.step t) p ∧ Enabled T sc u (contactAt c).x ∧ atContact c t ∧
      p+finishBank c t≤bank c.x s+fee
  renew : ∀ {c : Cursor sc u},Enabled T sc u (contactAt c).x → 0<(after c).debt u → ∀t,atContact c t →
    ∃ v q,Run C I prog t (.step v) q ∧ phaseIn (after c) v ∧
      q+bank (after c) v≤finishBank c t
  halt : ∀ {c : Cursor sc u},Enabled T sc u (contactAt c).x → (after c).debt u=0 → ∀t,atContact c t →
    ∃ o q,Run C I prog t (.finish o) q ∧
      reveal o=(contactAt c).x.harvest.result sc u ∧ q≤finishBank c t

variable (L : PhaseProgram T C I prog sc u fee)

theorem PhaseProgram.journal (path : Journal c js ans) (en : Enabled T sc u c.x)
    (s : Machine b f) (rep : L.phaseIn c.x s) :
    ∃ o p,Run C I prog s (.finish o) p ∧ reveal o=ans ∧ p≤L.bank c.x s+js.length*fee := by
  induction path generalizing s with
  | @endAt c ls ph done =>
    obtain ⟨t,p,run,last,view,bill⟩:=L.explore en ph s rep
    obtain ⟨o,q,finish,actual,cost⟩:=L.halt last done t view
    exact ⟨o,p+q,run.append finish,actual,by simp;omega⟩
  | @moreAt c ls js ans ph busy _ ih =>
    obtain ⟨t,p,run,last,view,bill⟩:=L.explore en ph s rep
    obtain ⟨v,q,go,fresh,cost⟩:=L.renew last busy t view
    obtain ⟨o,r,finish,actual,budget⟩:=ih (last.reenter busy) v fresh
    change r≤L.bank (after c) v+js.length*fee at budget
    refine ⟨o,p+(q+r),run.append (go.append finish),actual,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

structure PhaseLoading (start : Nat) : Prop where
  empty : u.m=0 → ∃p,Run C I prog (cold C I) (.finish (some [])) p ∧ p≤start
  odd : u.m%2=1 → ∃p,Run C I prog (cold C I) (.finish none) p ∧ p≤start
  pair : u.m=2 → ∃o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=two sc u ∧ p≤start
  large : 4≤u.m → u.m%2=0 → ∀ ok : Good T sc u (boot T sc u),
    ∃ s p,Run C I prog (cold C I) (.step s) p ∧ L.phaseIn (seed ok).x s ∧
      p+L.bank (seed ok).x s≤start

theorem PhaseProgram.all (full : Full u) (enter : PhaseLoading L start) :
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=Source.dispatch T sc u full ∧
      u.right (reveal o) ∧ p≤start+(u.m/2-1)*fee := by
  have aux (a : Answer) (bill : BillOf T sc u a) :
      ∃ o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=a ∧ p≤start+(u.m/2-1)*fee := by
    cases bill with
    | empty h =>
      obtain ⟨p,run,lim⟩:=enter.empty h
      exact ⟨_,p,run,rfl,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | odd h =>
      obtain ⟨p,run,lim⟩:=enter.odd h
      exact ⟨_,p,run,rfl,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | pair h _ =>
      obtain ⟨o,p,run,eq,lim⟩:=enter.pair h
      exact ⟨o,p,run,eq,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | full big even _ ok tx k trail len num _ _ _ _ _ =>
      obtain ⟨s,p,first,view,lim⟩:=enter.large big even ok
      have en : Enabled T sc u (seed ok).x :=
        ⟨big,even,Source.legal full (by omega),ok,Reach.start ok⟩
      obtain ⟨o,q,rest,eq,budget⟩:=L.journal trail en s view
      rw [show tx.length=u.m/2-1 by omega] at budget
      exact ⟨o,p+q,first.append rest,eq,by omega⟩
  obtain ⟨ok,bill⟩:=Source.allInputs T sc u full
  obtain ⟨o,p,run,eq,lim⟩:=aux _ bill
  exact ⟨o,p,run,eq,eq.symm ▸ ok,lim⟩

theorem PhaseProgram.wordBound {d w k C₀ C₁ : Nat}
    (full : Full u) (enter : PhaseLoading L start) (hn : 1≤u.n) (hk : 0<k)
    (width : w*w≤4*u.n)
    (boot : start≤C₀*max 1 u.m*u.n*u.n*w*(WordRAM.logUnit u.n)^d)
    (round : fee≤C₁*u.n*u.n*w*(WordRAM.logUnit u.n)^d) :
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ u.right (reveal o) ∧
      p^(2*k)≤((WordTime.coefficient (C₀+C₁) d k)*max 1 u.m)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨o,p,run,_,ok,bill⟩:=L.all full enter
  have z := invoiceBounds (c₁:=0) (rate:=0) (grand_of_full full) boot (by simp) round
  simp only [Nat.zero_mul,Nat.zero_add,invoiceScale] at z
  exact ⟨o,p,run,ok,WordTime.envelope hk hn width (Nat.le_trans bill z)⟩

/-- Field replay and clock/audit operations use distinct amortized bounds.
A sum of their natural-power envelopes is combined without analytic
assumptions in the native simulation. -/
theorem PhaseProgram.wordPower {k C₀ C₁ : Nat} (full : Full u) (enter : PhaseLoading L start)
    (boot : start^(2*k)≤(C₀*max 1 u.m)^(2*k)*u.n^(5*k+1))
    (round : fee^(2*k)≤C₁^(2*k)*u.n^(5*k+1)) :
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ u.right (reveal o) ∧
      p^(2*k)≤(2*max C₀ C₁*max 1 u.m)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨o,p,run,_,ok,bill⟩:=L.all full enter
  let M := max 1 u.m
  let q := 2*k
  let B := u.n^(5*k+1)
  let K := max C₀ C₁
  have count : u.m/2-1≤M := Nat.le_trans (Nat.sub_le ..)
    (Nat.le_trans (Nat.div_le_self ..) (le_max_right _ _))
  have time : p≤start+M*fee := Nat.le_trans bill (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  have fst : start^q≤(K*M)^q*B :=
    Nat.le_trans boot (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (le_max_left C₀ C₁)) _))
  have snd : (M*fee)^q≤(K*M)^q*B := by
    have h : fee^q≤K^q*B := Nat.le_trans round
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right C₀ C₁) _))
    simp only [Nat.mul_pow]
    calc
      _ ≤ M^q*(K^q*B) := Nat.mul_le_mul_left _ h
      _ = (K^q*M^q)*B := by ac_rfl
  have hm : (max start (M*fee))^q≤(K*M)^q*B := by
    rcases le_total start (M*fee) with h|h
    · rw [max_eq_right h];exact snd
    rw [max_eq_left h];exact fst
  have scale : start+M*fee≤2*max start (M*fee) := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
  refine ⟨o,p,run,ok,?_⟩
  change p^q≤(2*K*M)^q*B
  calc
    _ ≤ (2*max start (M*fee))^q := Nat.pow_le_pow_left (Nat.le_trans time scale) _
    _ ≤ (2*K*M)^q*B := by
      rw [Nat.mul_assoc,Nat.mul_pow 2,Nat.mul_pow 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hm

#print axioms PhaseProgram.all
#print axioms PhaseProgram.wordBound
#print axioms PhaseProgram.wordPower
end WordRAM.Native
