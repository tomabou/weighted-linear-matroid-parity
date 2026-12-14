import ForestOldLinks

/-!
The hidden immediate scan turns out to be empty. Idle ordinary lines
retain exactly equal endpoint prices in the executable input trace.
A hypothetical first hit admits a virtual leaf extension. Its two
senders would then collide *in price*; the virtual test edge excludes
only the erased interior–parent pairs, so no physical nonzero entry
to the new sender has to be assumed.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPricePlain ParityGrowthRun ForestPassive ForestLine.Executable

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y k g : Nat}
  {c : Choice} {s : State} {h : Nat → Lex P} {τ δ : Lex P}

def IdleEqual (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) :=
  ∀ i, source t.B (i/2) = false → s.parent (i/2) = none → h i = h (mate i)

omit [Field F] [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P]
  [OrderedAdd P] in
theorem idleSeed (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) :
    IdleEqual t (ParityGrowthEvent.base u sc t.B).h ParityGrowth.start := by
  intro i norm _
  have eq : i ∈ t.B ↔ mate i ∈ t.B := by
    rcases other (x:=i) rfl (partner i).1 (partner i).2 with ⟨a,b⟩|⟨a,b⟩
    · simp only [source,ParityDefect.single,pair] at norm
      grind
    simp only [source,ParityDefect.single,pair] at norm
    grind
  simp only [ParityGrowthEvent.base,ParityPriceDigits.initial,ParityDecode.signed,
    ParityDecode.cost,(partner i).1,eq]

omit [LE P] [Field F] [DecidableLE P] [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  [Std.IsLinearOrder P] [OrderedAdd P] in
theorem idleMoved (u : Input F P) (e : IdleEqual t h s) (δ : Lex P) :
    IdleEqual t (moved u t h s δ) s := by
  intro i norm old
  have same := e _ norm old
  simp only [ParityPricePlain.moved,ParityGuard.advance,frame,(partner i).1,norm,old,
    Bool.false_eq_true,↓reduceIte,ite_self,ParityGuard.move,same]

omit [LE P] [DecidableLE P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P]
  [OrderedAdd P] in
theorem idleGrow (u : Input F P) (e : IdleEqual t h s) (n : Nat) (τ : Lex P) :
    IdleEqual t h (ParityPriceScan.grow u t h τ n s) := by
  induction n generalizing s with
  | zero => exact e
  | succ n ih =>
    rw [ParityPriceScan.grow]
    split
    · exact e
    split
    · exact e
    apply ih
    intro i norm old
    apply e _ norm
    simp only [install] at old
    split at old <;> first | contradiction | assumption

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem idleDrive (u : Input F P) (sc : Scalars P) (n : Nat) (h : Nat → Lex P) (τ : Lex P)
    (e : IdleEqual t h s) (run : ParityGrowthSolve.drive u sc t n h τ s = some z) :
    IdleEqual t z.h z.forest := by
  induction n generalizing h τ s with
  | zero => contradiction
  | succ n ih =>
    rw [ParityGrowthSolve.drive] at run
    split at run
    · contradiction
    rename_i d hd
    dsimp only at run
    have eq := idleGrow u (idleMoved u e d) (ids u).length (τ+d)
    split at run
    · exact ih _ _ eq run
    cases run
    exact eq

theorem fromPending (pend : ParityEncounter.Pending u sc t z) : IdleEqual t z.h z.forest :=
  idleDrive u sc _ _ _ (idleSeed u sc t) pend.2.2.1

theorem noDiscovery (eq : IdleEqual t z.h z.forest)
    (sx : q.initial x) (hg : g/2 ∈ idle u t z) : ¬q.tightEdge x g := by
  intro hit
  have run : q.Reach q.initial (idle u t z) := .start
  have after := Reach.add run sx hg hit
  obtain ⟨m⟩ := q.model after
  obtain ⟨a,ha⟩ := m.visible x (.inl sx)
  obtain ⟨b,hb⟩ := m.visible (mate g) (.inr rfl)
  have same := (partner g).1
  have ext : ¬q.lines (mate g/2) := by rw [same]; exact (passive run _ hg).2
  have ne : m.tree.unit a ≠ m.tree.unit b := by
    intro e
    have val := m.classed _ _ e
    rw [ha,hb] at val
    rcases val with l|l
    · rw [same] at l
      exact (active run x sx).2 (l.symm ▸ hg)
    exact ext l.2
  have no : ∀ r, q.parent.map axis = some r → r ≠ mate g := by
    intro r pr e
    obtain ⟨i,_,v⟩ := Option.map_eq_some_iff.mp pr
    have h := active run _ (.inr i.property)
    have w : i.val/2 = g/2 := (congrArg (fun j => j/2) (v.trans e)).trans same
    exact h.2 (w.symm ▸ hg)
  let test := fun i j : Nat => i = x ∧ j = mate g
  have erased : ∀ r, q.parent.map axis = some r → ∀ y, mask q.lines y = true →
      ¬test y r ∧ ¬test r y := by
    intro r pr y h
    exact ⟨fun e => no _ pr e.2,fun e => by rw [e.2,ForestLine.outside ext] at h; contradiction⟩
  obtain ⟨notSrc,notFound⟩ := _root_.of_decide_eq_true (List.mem_filter.mp hg).2
  have zero : z.h (m.addr a) + z.h (m.addr b) = 0 := by
    rw [ha,hb,←eq _ notSrc notFound]
    exact hit.2
  exact m.watch.noSecond erased ne zero ⟨ha,hb⟩

theorem resultEmpty (pend : ParityEncounter.Pending u sc t z) (q : Post w) :
    q.result = (q.roster,idle u t z) := by
  have no : (pairs q.roster (idle u t z)).find? (test q.table t.B z.h) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨x,g⟩ m eq
    obtain ⟨sx,hg⟩ := enumerated.mp m
    exact noDiscovery (fromPending pend) ((q.rosterSpec _).mp sx) hg (q.observed.mp eq)
  rw [result]
  cases (idle u t z).length with
  | zero => rfl
  | succ n => rw [sweep,no]

theorem startRoles (pend : ParityEncounter.Pending u sc t z) (h : Readout c q) :
    (∀ i, i ∈ (Executable.start u t z c).R ↔ q.initial i) ∧
    (Executable.start u t z c).L = idle u t z := by
  rw [startEq h,resultEmpty pend]
  exact ⟨q.rosterSpec,rfl⟩

theorem parentFrom (pend : ParityEncounter.Pending u sc t z) (even : u.m%2=0)
    (h : Readout c q) (old : z.forest.parent k = some x) (out : ¬q.lines k) :
    q.Anchor (Executable.start u t z c) x (z.forest.gate k) :=
  oldAnchor pend.1 h (computedGap u sc even pend.2.1 pend.1 pend.2.2.1) old out

#print axioms idleSeed
#print axioms idleMoved
#print axioms idleGrow
#print axioms idleDrive
#print axioms fromPending
#print axioms noDiscovery
#print axioms resultEmpty
#print axioms startRoles
#print axioms parentFrom
end ForestLine.Post
