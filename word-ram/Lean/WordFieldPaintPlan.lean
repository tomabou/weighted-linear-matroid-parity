import WordFieldPaintSelect
/-! No dynamic test table: one of five fixed routines suffices.
For a birth the two masks are the post-fold block comparison restricted
to old physical names. New tip and bud slots fail the old-name test. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Painter
open Gate (Spec spec mask Selected)
open RollCode (Tape)
open StencilRelink (Buffer)
open StencilCode (Runs)
open StencilPort (header)
variable {N high limit target D : Nat} {X Y : Tape F}
    {stage : Nat→Nat} {J : Spec} {M : Mode} {t : TensorBlocks.Table}


structure Formula (z : Frontline F P) (stage : Nat→Nat) (N : Nat)
    (J : Spec) (M : Mode) (limit target : Nat) : Prop where
  stale : M.stale=((!J.rev).toNat,J.rev.toNat)
  fresh : ∀ i,live z i → choose M (stage i) (z.desk.s.g.block i) N limit target=
    ((J.lhs i).toNat,(J.rhs i).toNat)

inductive Job where
  | release
  | project (rev : Bool)
  | attach (rev : Bool)

def Job.rev : Job→Bool
  | .release => false
  | .project r | .attach r => r
def Job.border : Job→Bool
  | .attach _=>true
  | _=>false

def Job.mode : Job→Mode
  | .release => ⟨false,(0,1),(0,1),(1,0)⟩
  | .project true => ⟨true,(0,0),(1,0),(0,1)⟩
  | .project false => ⟨true,(0,0),(0,1),(1,0)⟩
  | .attach true => ⟨false,(0,0),(1,1),(0,1)⟩
  | .attach false => ⟨false,(0,0),(1,1),(1,0)⟩

structure Fits (z : Frontline F P) (stage : Nat→Nat) (N : Nat)
    (J : Spec) (job : Job) (limit target : Nat) : Prop extends
    Formula z stage N J job.mode limit target where
  rev : J.rev=job.rev
  signed : J.border=job.border

def Can (s z : Frontline F P) (p : Plan) :=
  ∀ {name stage top high N}, Indexed s name top → Agree s z name stage top high → high≤N →
    ∃ job limit target, Fits z stage N (spec p) job limit target

theorem release (s z : Frontline F P) (d r : Nat) : Can s z (.openAt d r) := by
  intro name stage top high N _ a sm
  refine ⟨.release,0,0,⟨⟨rfl,?_⟩,rfl,rfl⟩⟩
  intro i hi
  have lo:=Nat.lt_of_lt_of_le (a.lt i hi) sm
  simp [Job.mode,choose,Nat.not_lt_of_ge (Nat.le_of_lt lo),spec]

theorem projection (s z : Frontline F P) (rev : Bool) (d r e : Nat) :
    Can s z (.project rev d r e) := by
  intro name stage top high N _ a sm
  let dst:=if e∈z.desk.shelf.axes then stage e else N
  have matchAt (i : Nat) (hi : live z i) : stage i=dst ↔ i=e := by
    have lo:=Nat.lt_of_lt_of_le (a.lt i hi) sm
    unfold dst
    split
    next h=> exact ⟨a.inj i e hi h,fun g=>congrArg _ g⟩
    next h=> exact ⟨fun g=>by omega,fun g=>False.elim (h (g ▸ hi))⟩
  refine ⟨.project rev,N,dst,⟨⟨by cases rev <;> rfl,?_⟩,by cases rev <;> rfl,by cases rev <;> rfl⟩⟩
  intro i hi
  have lo:=Nat.lt_of_lt_of_le (a.lt i hi) sm
  cases rev <;> simp [Job.mode,choose,Nat.not_lt_of_ge (Nat.le_of_lt lo),lo,spec,matchAt i hi] <;>
    split <;> simp_all

variable {t₀ : Nat} {C : Cutout}

theorem inside (v : Indexed s name top)
    (a : Agree s (latch s C t₀ d) name stage top high)
    (fr : s.desk.shelf.Fresh (s.desk.tag C t₀ d)) (pl : s.desk.s.Plan C t₀ d)
    (hi : live (latch s C t₀ d) i) :
    (s.desk.tag C t₀ d).inside i=true ↔
      stage i<top ∧ (latch s C t₀ d).desk.s.g.block i=s.desk.s.tipKey C := by
  have on : i∈(s.desk.shelf.applyClip (s.desk.tag C t₀ d)).axes:=hi
  rcases Shelf.axisRead.mp on with old|⟨_,pair⟩
  · have nt : i≠t₀:=fun e=>fr.1 (e ▸ old)
    have nd : i≠d:=fun e=>fr.2.1 (e ▸ old)
    have lt : stage i<top:=by rw [a.keep _ old hi];exact v.lt _ old
    rw [Desk.tag,Shelf.inside fr old]
    change _ ↔ _ ∧ (if i=t₀ ∨ i=d then _ else C.fuse s.desk.s.g.block i)=_
    simp only [lt,true_and,ite_eq_right (show ¬(i=t₀ ∨ i=d) by omega),Cutout.fuse]
    split
    next h=>exact iff_of_true h rfl
    next h=>
      constructor
      · exact fun p=>False.elim (h p)
      intro e
      exact False.elim (h (by rw [e];exact pl.tip))
  have notOld : ¬live s i := by
    change i=t₀ ∨ i=d at pair
    rcases pair with rfl|rfl
    · exact fr.1
    exact fr.2.1
  have h:=a.new _ notOld hi
  change i=t₀ ∨ i=d at pair
  rcases pair with rfl|rfl <;> simp [Desk.tag,Cutout.clip,Nat.not_lt_of_ge h]

theorem attach (fr : s.desk.shelf.Fresh (s.desk.tag C t₀ d)) (pl : s.desk.s.Plan C t₀ d)
    (rev : Bool) (r g u v : Nat) :
    Can s (latch s C t₀ d) (.attach rev (s.desk.tag C t₀ d).inside r g u v) := by
  intro name stage top high N old a sm
  refine ⟨.attach rev,top,s.desk.s.tipKey C,
    ⟨⟨by cases rev <;> rfl,?_⟩,by cases rev <;> rfl,by cases rev <;> rfl⟩⟩
  intro i hi
  have lo:=Nat.lt_of_lt_of_le (a.lt i hi) sm
  have eq:=inside old a fr pl hi
  cases rev <;> cases e : (s.desk.tag C t₀ d).inside i <;>
    simp [Job.mode,choose,spec,Nat.not_lt_of_ge (Nat.le_of_lt lo),←eq,e]

theorem birthFits (fr : s.desk.shelf.Fresh (s.desk.tag C t₀ d)) (pl : s.desk.s.Plan C t₀ d) :
    let p:=birth s.desk.shelf (s.desk.tag C t₀ d)
    p=.idle ∨ Can s (latch s C t₀ d) p := by
  unfold birth
  cases e : (s.desk.tag C t₀ d).stem with
  | none => exact .inl rfl
  | some r =>
    dsimp only;right;split <;> exact attach fr pl _ _ _ _ _

#print axioms release
#print axioms projection
#print axioms birthFits
end Painter
end WordField
