import WordCPUPhaseProgram

namespace WordRAM.Native
open Lean.Grind Ordinary ParityCode PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
set_option linter.unusedSectionVars false

variable {F P : Type} {b f : Nat} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {T : TensorBlocks.Table} {C : Codec F f} {I : InputROM b f}
  {prog : List Code} {sc : Scalars P} {u : Input F P}
  {fee start : Nat}

/-- The native clock, sender and augmentation receipts naturally expose a
single composed run per phase rather than a particular intermediate PC. -/
structure WholeProgram (T : TensorBlocks.Table) (C : Codec F f) (I : InputROM b f)
    (prog : List Code) (sc : Scalars P) (u : Input F P) (fee : Nat) where
  input : Sheet F P→Machine b f→Prop
  credit : Sheet F P→Nat
  again : ∀ {c : Cursor sc u} {ls : List (Invoice F P)}, Enabled T sc u c.x →
    Phase c ls → 0<(after c).debt u → ∀s,input c.x s →
    ∃v q,Run C I prog s (.step v) q ∧ input (after c) v ∧ q+credit (after c)≤credit c.x+fee
  done : ∀ {c : Cursor sc u} {ls : List (Invoice F P)}, Enabled T sc u c.x →
    Phase c ls → (after c).debt u=0 → ∀s,input c.x s →
    ∃o q,Run C I prog s (.finish o) q ∧ reveal o=(contactAt c).x.harvest.result sc u ∧ q≤credit c.x+fee

namespace WholeProgram
variable (L : WholeProgram T C I prog sc u fee)

theorem journal {c : Cursor sc u} {js : List (List (Invoice F P))} {ans : Answer}
    (path : Journal c js ans) (en : Enabled T sc u c.x)
    (s : Machine b f) (rep : L.input c.x s) :
    ∃o p,Run C I prog s (.finish o) p ∧ reveal o=ans ∧ p≤L.credit c.x+js.length*fee := by
  induction path generalizing s with
  | @endAt c ls ph done =>
    obtain ⟨o,q,r,h,j⟩:=L.done en ph done s rep
    exact ⟨o,q,r,h,by simpa using j⟩
  | @moreAt c ls js ans ph busy _ ih =>
    obtain ⟨v,q,r,b,h⟩:=L.again en ph busy s rep
    have reached : Enabled T sc u (contactAt c).x :=
      ⟨en.big,en.even,en.legal,en.good,en.reached.each _⟩
    obtain ⟨o,t,run,ans,bill⟩:=ih (reached.reenter busy) v b
    change t≤L.credit (after c)+js.length*fee at bill
    refine ⟨o,q+t,r.append run,ans,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

structure Loading (start : Nat) : Prop where
  empty : u.m=0 → ∃p,Run C I prog (cold C I) (.finish (some [])) p ∧ p≤start
  odd : u.m%2=1 → ∃p,Run C I prog (cold C I) (.finish none) p ∧ p≤start
  pair : u.m=2 → ∃o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=two sc u ∧ p≤start
  large : 4≤u.m → u.m%2=0 → ∀ ok : Good T sc u (boot T sc u),
    ∃s p,Run C I prog (cold C I) (.step s) p ∧ L.input (seed ok).x s ∧
      p+L.credit (seed ok).x≤start

theorem all (full : Full u) (load : Loading L start) :
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=Source.dispatch T sc u full ∧
      u.right (reveal o) ∧ p≤start+(u.m/2-1)*fee := by
  have cert (a : Answer) (bill : BillOf T sc u a) :
      ∃o p,Run C I prog (cold C I) (.finish o) p ∧ reveal o=a ∧ p≤start+(u.m/2-1)*fee := by
    cases bill with
    | empty h =>
      obtain ⟨p,run,lim⟩:=load.empty h
      exact ⟨_,p,run,rfl,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | odd h =>
      obtain ⟨p,run,lim⟩:=load.odd h
      exact ⟨_,p,run,rfl,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | pair h _ =>
      obtain ⟨o,p,run,eq,lim⟩:=load.pair h
      exact ⟨o,p,run,eq,Nat.le_trans lim (Nat.le_add_right _ _)⟩
    | full big even _ ok tx k trail len num _ _ _ _ _ =>
      obtain ⟨s,p,first,view,lim⟩:=load.large big even ok
      have en : Enabled T sc u (seed ok).x :=
        ⟨big,even,Source.legal full (by omega),ok,Reach.start ok⟩
      obtain ⟨o,q,rest,eq,budget⟩:=L.journal trail en s view
      rw [show tx.length=u.m/2-1 by omega] at budget
      exact ⟨o,p+q,first.append rest,eq,by omega⟩
  obtain ⟨ok,bill⟩:=Source.allInputs T sc u full
  obtain ⟨o,p,run,eq,lim⟩:=cert _ bill
  exact ⟨o,p,run,eq,eq.symm ▸ ok,lim⟩

theorem wordPower {k C₀ C₁ : Nat} (full : Full u) (enter : Loading L start)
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


#print axioms wordPower
#print axioms journal
#print axioms all
end WholeProgram
end WordRAM.Native
