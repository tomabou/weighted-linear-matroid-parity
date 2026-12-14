import PortLaunchTracked

/-! Splice one concrete paid transition into a residual controller.
The splice imports neither a new phase nor a larger budget. The
accepted controller state must be the precise resulting inner state
with the actual post-book at the actual post-PC. -/
namespace PortLaunch.Tracking
open Lean.Grind ParityCode ParityRectRun PortChart PortPrefix
open TensorBlocks (Table)
open RollKernel (Recipe)
open PortRoute (Route)
open PortDispatchSteps (Transition)
open PortTracked (Interior)
open PortTracked (front back)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {middle rest gap tail α β : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {x y : Ctrl F P} {u : Input F P} {sc : Scalars P}
  {v w : Book F P} {b : PhaseMachine.Bill} {p q : Ctrl F P → Prop}

variable [DecidableEq P]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem anchor (h : Interior a price reject ret middle gap tail sc u c deg) (big : 4≤u.m)
    (cert : Certified u.m u.n v) (gt : size v < size w)
    (first : Route a ret (front a price reject middle) (back a price reject ret middle gap tail)
      sc u c deg v w (diff (spent u.n w) (spent u.n v)) x (h.inside (u.m-4) w)) :
    ∃ g : Interior a price reject ret middle gap tail sc u c deg,
      g.boundary (u.m-2) x := by
  let g : Interior a price reject ret middle gap tail sc u c deg := {
    boundary := fun n z => h.boundary n z ∨ n=u.m-2 ∧ z=x
    inside := fun n t z => h.inside n t z ∨ n=u.m-4 ∧ t=v ∧ z=x
    enter := by
      intro n z m
      rcases m with m|⟨n',rfl⟩
      · obtain ⟨t,ok,e⟩ := h.enter n z m
        exact ⟨t,ok,.inl e⟩
      exact ⟨v,cert,.inr ⟨by omega,rfl,rfl⟩⟩
    advance := by
      intro n t z ok m
      rcases m with m|⟨rfl,rfl,rfl⟩
      · obtain ⟨s,a'⟩ := h.advance n t z ok m
        rcases a' with ⟨lt,move⟩|move
        · exact ⟨s,.inl ⟨lt,relaxRoute move (fun _ p => .inl p)⟩⟩
        exact ⟨s,.inr (relaxRoute move (fun _ p => .inl p))⟩
      exact ⟨w,.inl ⟨gt,relaxRoute first (fun _ p => .inl p)⟩⟩
    stop := by
      intro z m
      rcases m with m|m
      · exact h.stop z m
      omega }
  exact ⟨g,.inr ⟨rfl,rfl⟩⟩

theorem resumeHost (c64 : 64 ≤ c)
    (next : ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
      [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
      (D : Job F P) (z : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
        D.header=StencilPort.header a.tab → Resumed a.tab price D z →
        ∃ h : Interior a price reject ret (insert a.tab price rest) gap tail D.sc D.u c deg,
          h.inside (D.u.m-4) (nextLog a.tab D z) z) :
    PortTracked.Host a price reject ret (insert a.tab price rest) gap tail c deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D x res head start
  obtain ⟨z,i,r,lim,m⟩ := resumeCombined a reject ret rest gap tail start
  obtain ⟨h,s⟩ := next F P D z res head m
  obtain ⟨ok,ex,st⟩ := m.raw.log
  exact anchor h D.start.large start.state.saved st
    (.single ok ex (.host rfl rfl r
      (Nat.le_trans (show i ≤ 4096*D.u.n by omega) (PortOuterDebit.pay (snapshot a.tab D z)
        (PortPivot.phase2 D.u D.d).M D.positive c64 deg (PortDispatchLedger.kernel a D.u.n))) s))

#print axioms anchor
#print axioms resumeHost

end PortLaunch.Tracking
