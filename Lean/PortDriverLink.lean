import PortGoal
import SinglePortDriver
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Connect the actual fixed wrapper to the actual one-port control loop.
Only body segments remain as a premise; the wrapper is proved here with
the generalized terminal certificate, not the older paired-dummy one. -/
namespace PortDriverLink
open Lean.Grind ParityCode ParityMachine ParityRectRun ParitySquare
open PortController FiveMachine
variable {F P S J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {body : Program} {d : SinglePortDriver.Driver F P S J}
  {u : Input F P} {sc : Scalars P}

structure ExitShape (u : Input F P) (x : Ctrl F P) : Prop where
  pc : x.pc = 22
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  count : x.index 4 = u.g + u.m/2
  empty : x.result = []

structure Replay (body : Program) (d : SinglePortDriver.Driver F P S J)
    (u : Input F P) (sc : Scalars P) (init final : Nat) where
  related : S → Ctrl F P → Prop
  boot : ∀ x, Entry sc u x →
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ init ∧
      related (SinglePortDriver.start d u) y
  take : ∀ s x t w, related s x → 0 < d.sources s → d.phase s = some (t,w) →
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ w ∧ related t y
  done : ∀ s x, related s x → d.sources s = 0 →
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ final ∧
      ExitShape u y ∧ selected u y.field = d.basis s

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem from_state {init final : Nat} (c : Replay body d u sc init final)
    {k w : Nat} {a : Answer} {s : S} {x : Ctrl F P} (rel : c.related s x)
    (h : SinglePortDriver.run d u sc k s = some (a,w)) :
    ∃ e y j, Segment (step body sc u) x y j ∧ j ≤ w+final ∧
      ExitShape u y ∧ selected u y.field = d.basis e ∧ d.sources e = 0 ∧
      a = SinglePortDriver.output d u sc e ∧
      ∀ (I : S → Prop) period, SinglePortDriver.Local d u sc I period → I s → I e := by
  induction k generalizing s x w a with
  | zero =>
    by_cases done : d.sources s = 0
    · simp [SinglePortDriver.run,done] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨y,j,seg,lim,shell,out⟩ := c.done s x rel done
      exact ⟨s,y,j,seg,by simpa using lim,shell,out,done,rfl,fun _ _ _ => id⟩
    · simp [SinglePortDriver.run,done] at h
  | succ k ih =>
    by_cases done : d.sources s = 0
    · simp [SinglePortDriver.run,done] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨y,j,seg,lim,shell,out⟩ := c.done s x rel done
      exact ⟨s,y,j,seg,by simpa using lim,shell,out,done,rfl,fun _ _ _ => id⟩
    cases e : d.phase s with
    | none => simp [SinglePortDriver.run,done,e] at h
    | some tw =>
      obtain ⟨t,b⟩ := tw
      cases run : SinglePortDriver.run d u sc k t with
      | none => simp [SinglePortDriver.run,done,e,run] at h
      | some aw =>
        obtain ⟨ans,w'⟩ := aw
        simp [SinglePortDriver.run,done,e,run] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨v,l,seg,lim,rel'⟩ := c.take s x t b rel (by omega) e
        obtain ⟨q,y,j,f,lim',shell,out,endSrc,endAns,keep⟩ := ih rel' run
        refine ⟨q,y,_,PortController.join seg f,by omega,shell,out,endSrc,endAns,?_⟩
        intro I period valid inv
        obtain ⟨s',w,go,inv',_,_⟩ := valid.step s inv (by omega)
        rw [e,Option.some.injEq,Prod.mk.injEq] at go
        exact keep I period valid (go.1 ▸ inv')

theorem even {init final period : Nat} {I : S → Prop}
    (h : SinglePortDriver.Local d u sc I period) (c : Replay body d u sc init final)
    (ev : u.m % 2 = 0) {x : Ctrl F P} (entry : Entry sc u x) :
    ∃ a w j y, Segment (step body sc u) x y j ∧ j ≤ init+w+final ∧
      SinglePortDriver.solve d u sc = some (a,w) ∧ u.right a ∧
      ∃ r, r ≤ 3*(u.m/2)+5*u.g+3 ∧ Walk (step body sc u) y r a := by
  obtain ⟨ans,w,ret,right,_⟩ := SinglePortDriver.solve_spec d u sc h
  obtain ⟨inv,_⟩ := h.boot ev
  obtain ⟨v,l,seg,lim,rel⟩ := c.boot x entry
  have run : SinglePortDriver.run d u sc (u.m/2) (SinglePortDriver.start d u) = some (ans,w) := by
    have notOdd : u.m % 2 ≠ 1 := by omega
    simpa [SinglePortDriver.solve,notOdd] using ret
  obtain ⟨s,y,j,f,lim',shell,eq,done,output,keep⟩ := from_state c rel run
  have term := h.finish s (keep I period h inv) done
  have m := SinglePortStart.project u sc ev (TerminalOddCheck.sound _ _ _ _ _ _ term)
  rw [← eq] at m
  obtain ⟨r,len,exec⟩ := PortController.scans body sc (u:=u) (x:=y) _
    shell.pc shell.count shell.zero shell.width shell.empty
  have a : ans = PortController.answer u y.field (u.m/2) := by
    rw [output,SinglePortDriver.output,← eq,PortController.selectedDecode sc m]
  refine ⟨ans,w,_,y,PortController.join seg f,by omega,ret,right, r,len,?_⟩
  simpa only [a] using exec


section Main

structure LocalBody (body : Program) (u : Input F P) (sc : Scalars P) (period : Nat) where
  S : Type
  J : Type
  d : SinglePortDriver.Driver F P S J
  inv : S → Prop
  init : Nat
  final : Nat
  semantic : SinglePortDriver.Local d u sc inv period
  instructions : Replay body d u sc init final
  overhead : init+final ≤ period

def Unit (c deg : Nat) (R : Nat → Nat) (n : Nat) :=
  c * (n.log2+1)^deg * FiveBound.phase n (FiveBound.width n) (R n) 0

def UniformBody (body : Program) (c deg : Nat) (R : Nat → Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (u : Input F P) (sc : Scalars P), u.Legal → u.m%2 = 0 →
    Nonempty (LocalBody body u sc (Unit c deg R u.n))

def UniformPhases : Prop :=
  ∀ k : Nat, 0 < k → ∃ (body : Program) (c deg C : Nat) (R : Nat → Nat),
    (∀ n, 0 < n → R n^(2*k) ≤ C^(2*k)*n^(4*k+1)) ∧ UniformBody body c deg R

/-- Main theorem reduction for the concrete one-port wrapper. The only
input is the construction of the uniform compiled body and its local
phase refinements; arithmetic exponents, odd cases, decoding, halt and
precise instruction-count composition are all derived. -/
theorem target (h : UniformPhases) : FiveMachine.Goal := by
  intro k hk
  obtain ⟨body,c,deg,C,R,prices,bodyRefines⟩ := h k hk
  obtain ⟨A,pos,bill⟩ := SinglePortDriver.precision hk R prices c deg
  refine ⟨program body,2*(A+24),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal _
  by_cases ev : u.m%2 = 0
  · obtain ⟨impl⟩ := bodyRefines F P u sc legal ev
    obtain ⟨x,p,instr,lim,entry⟩ := startup body sc ev
    obtain ⟨a,w,j,y,seg,sz,ret,right,r,len,emits⟩ :=
      even impl.semantic impl.instructions ev entry
    obtain ⟨ans,spent,once,_,time⟩ := bill F P impl.S impl.J impl.d u sc impl.inv
      impl.init impl.final legal.1 (Nat.lt_of_lt_of_le legal.1 legal.2.1) impl.semantic impl.overhead
    rw [ret,Option.some.injEq,Prod.mk.injEq] at once
    have bd : (impl.init+w+impl.final)^(2*k) ≤ (A*u.m)^(2*k)*u.n^(5*k+2) := by
      rw [once.2]
      exact time
    refine ⟨_,a,run_iff.mpr ⟨chain instr (chain seg emits),Nat.le_refl _⟩,right,?_⟩
    apply PortController.charge legal.1 legal.2.1 bd
    have hm := legal.2.1
    have hp := legal.1
    unfold Input.n at *
    omega
  · exact PortController.solvedOdd body sc u k A legal (by omega)

end Main

#print axioms from_state
#print axioms even
#print axioms target
end PortDriverLink
