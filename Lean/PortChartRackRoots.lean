import PortChartRackSeed

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
   ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}


variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

open ParityPriceRead (Enc)
open ParityGrowth (sign)
open ForestLine (coeff mate)
variable {e : Nat×Nat} {t : Nat}

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem OpenPhase.speaking (r : OpenPhase sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) (i : Nat) (mi : i=e.1 ∨ i=e.2) :
    s.desk.s.g.role i=.plus := by
  have m := r.base.escrow.sourceRole r.base.armed.ready.table r.base.armed.ready.side
    r.base.plain r.free me one
  rcases mi with rfl|rfl
  · exact m.1
  exact m.2.1

theorem rootsStart (boot : PortWeighted.Started T program D y₀) :
    Roots D.sc D.u (PortLaunch.frontline D.u D.sc T y₀) := by
  let s := PortLaunch.frontline D.u D.sc T y₀
  have base := OpenPhase.actual boot
  intro e me one
  have exactB : s.desk.shelf.B = PortLaunch.B D := by
    change (PortLaunch.desk D.u D.sc T y₀).shelf.B=_
    rw [PortLaunch.shelfRead boot]
    rfl
  constructor
  · have on : e.1∈residual D.u D.d := by
      rw [←singles D.even D.offer]
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨me,by rw [←show s.desk.shelf.B=(phase2 D.u D.d).B from exactB];exact one⟩,rfl⟩
    have v : e.1∈s.desk.shelf.B := by
      rw [exactB,PortLaunch.B,target_B D.even D.offer]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ on)
    intro r
    change single s.desk.shelf.B e=true at one
    simp [single,v,show e.2∈s.desk.shelf.B from r] at one
  intro i mi
  have m := base.speaking me one i mi
  change (PortLaunch.load D.u D.sc y₀).g.role i=.plus at m
  have hi := PortLaunch.visible boot.fresh.signed m
  rw [PortLaunch.roleRead boot.fresh.signed] at m
  change Enc D.sc (PortLaunch.read D.u y₀ i - -(PortLaunch.signedTime D.u D.sc y₀))
    (ParityRoute.code (ForestPlain.piece s.desk.shelf.B i) _)
  rw [PortLaunch.readExact boot.fresh.signed hi,PortLaunch.exactTime boot.fresh.signed,exactB]
  exact PortLaunch.code D m

variable {v₂ : Books P}
omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Roots.check (v : Roots sc u s) (base : OpenPhase sc u s w)
    (watch : Sweeper.Check sc u s w z v₂ n) : Roots sc u z := by
  cases watch with
  | stay => exact v
  | clock _ _ _ _ =>
    intro e me one
    obtain ⟨off,price⟩ := v e me one
    refine ⟨off,?_⟩
    intro i mi
    have m:=base.speaking me one i mi
    simp only [Frontline.shift,Desk.bump,Book.bump,ParityGuard.advance,m,move]
    rw [show ∀ x y t : Lex P,x-t-(y-t)=x-y by intros;grind]
    exact price i mi

theorem Roots.step (v : Roots sc u s) (base : OpenPhase sc u s w)
    (cl : Sweeper.Clear s) (step : s.next=some z) : Roots sc u z := by
  have stem := Journey.basis (.zero base.base step)
  unfold Roots
  rw [stem]
  intro e me one
  obtain ⟨off,price⟩ := v e me one
  refine ⟨off,?_⟩
  intro x mx
  have prior := base.speaking me one x mx
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases f : s.desk.discover with
    | none => simp [f] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [f,Option.some.injEq] at step
      subst z
      exact price x mx
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (cl.structural base m eq).1
      have dh : (how.apply s.desk c t (t+1)).s.g.h x=s.desk.s.g.h x := by
        rw [resp];exact (Book.oldAxis (s.desk.fresh c) (base.base.armed.ready.live.live prior)).1
      have same : (how.apply s.desk c t (t+1)).s.origin=s.desk.s.origin := by rw [resp];rfl
      change Enc sc ((how.apply s.desk c t (t+1)).s.g.h x -
        (how.apply s.desk c t (t+1)).s.origin) _
      rw [dh,same]
      exact price x mx
    simp [eq] at step

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Roots.sweep (v : Roots sc u s) (fix : Sweeper.Repair sc u w s z n) :
    Roots sc u z := by
  cases fix with
  | free => exact v
  | sweep trail =>
    have ⟨book,_,_,_,basis,_⟩ := trail.structural
    unfold Roots; rw [book,basis];exact v

theorem Sweeper.Travel.roots (trail : Sweeper.Travel sc u s w z v n m l)
    (base : OpenPhase sc u s w) (old : Roots sc u s) : Roots sc u z := by
  induction trail with
  | finish watch _ => exact old.check base watch
  | proceed watch h q step fix _ ih =>
    apply ih _ (((old.check base watch).step h q step).sweep fix)
    have now := h.keep (.zero h.base step)
    cases fix with
    | free => exact now
    | sweep tr => exact tr.phase now

#print axioms OpenPhase.speaking
#print axioms rootsStart
#print axioms Roots.check
#print axioms Roots.step
#print axioms Roots.sweep
#print axioms Sweeper.Travel.roots
end PortChart.Exit
