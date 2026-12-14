import PortLaunchRecover
import ForestDeskState

/-!
A total mathematical decoder from a started finite-machine controller
to the external search arrays. It reads the signed price bank and the
buffer's dense base only, not the history used to certify them.
-/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart ForestLine.Executable
  PortWeighted ParityGuard
open TensorBlocks (Table)

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F]

def matrix (u : Input F P) (t : Table) (y : Ctrl F P) (i j : Nat) :=
  let N := 64*u.n
  if i<N ∧ j<N then y.field (y.index (StencilPort.header t+1)+i*N+j)
  else 0

def launchFrame (u : Input F P) (sc : Scalars P) (y : Ctrl F P) : Frame Nat Nat (Lex P) :=
  let d := bid u sc y
  { block := fun i => i/2
    h := read u y
    pos := fun i => decide (i ∈ (phase2 u d).B)
    role := fun i => if (residual u d).any (fun k => k/2 == i/2) then .plus else .idle }

def load (u : Input F P) (sc : Scalars P) (y : Ctrl F P) : Book P :=
  let g := launchFrame u sc y
  ⟨g,List.range (grand u),ForestLine.coeff (phase2 u (bid u sc y)).B,id,
    fun _ => none,fun _ => 0,fun _ => 0,fun i => decide (g.role i = .plus),-signedTime u sc y⟩

def desk (u : Input F P) (sc : Scalars P) (t : Table) (y : Ctrl F P) : Desk F P :=
  let p := phase2 u (bid u sc y)
  ⟨⟨p.B,p.N,[],[],matrix u t y,fun _ _ => 0⟩,load u sc y⟩

def roster (u : Input F P) (sc : Scalars P) (y : Ctrl F P) :=
  (List.range (span u)).filter (fun i => (load u sc y).candidate i)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {y : Ctrl F P} {i j : Nat} {t : Table} {price : Cmd}

theorem roleRead (s : Signed D y) :
    (load D.u D.sc y).g.role = (current D).role := by
  simp only [load,launchFrame,current,cutFreeSearch,exactBid s]

theorem visible (s : Signed D y) (m : (load D.u D.sc y).g.role i = .plus) :
    i < span D.u := by
  rw [roleRead s] at m
  have n := (index D m).1
  have := totalColumns D.u D.even
  omega

theorem rosterRead (s : Signed D y) :
    i ∈ roster D.u D.sc y ↔ (load D.u D.sc y).g.role i = .plus := by
  rw [roster,List.mem_filter,List.mem_range]
  change i < span D.u ∧ decide ((load D.u D.sc y).g.role i = Role.plus) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨visible s m,m⟩⟩

theorem enrollment (s : Signed D y) :
    (load D.u D.sc y).Enrollment (roster D.u D.sc y) := by
  refine ⟨fun _ => rosterRead s,?_,?_⟩
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Book.enroll,Bool.or_eq_true,decide_eq_true_eq,rosterRead s]
    simp [load]
  intro x r m e
  contradiction

theorem allRoots (s : Signed D y) :
    (load D.u D.sc y).Catalogue D.sc := by
  let b := load D.u D.sc y
  refine ⟨?_,?_⟩
  · intro x m
    have old := m
    rw [roleRead s] at old
    obtain ⟨low,src⟩ := index D old
    have a : b.Single (B D) (x/2) := by
      refine ⟨List.mem_range.mpr low,rfl,?_,iff_of_true rfl src,fun _ h => h.2,?_⟩
      · simp only [b,load,exactBid s,B]
      intro ns
      exact False.elim (Bool.false_ne_true (ns.symm.trans src))
    apply a.card (enrollment s) (x:=x) ⟨m,rfl⟩
    intro i e
    have hi := e.1
    change (load D.u D.sc y).g.role i = .plus at hi
    have n := visible s hi
    rw [roleRead s] at hi
    change ParityPriceRead.Enc D.sc (read D.u y i - -(signedTime D.u D.sc y)) _
    rw [readExact s n,exactTime s]
    exact code D hi
  intro i r m p
  contradiction

#print axioms roleRead
#print axioms visible
#print axioms rosterRead
#print axioms enrollment
#print axioms allRoots

end PortLaunch
