import PortAtlasWatch
/-! Save, scan, restore: exact ownership and role recovery despite the
intermediate heap being entitled to the entire scratch arena. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}

structure Echo (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) : Prop where
  saved : ∃ z, Preserved t D.u R x z ∧ Kept t D R z y
  back : ∀ j,mark D.u.n R≤j → j<mark D.u.n R+spanShadow D.u → y.index j=x.index j

theorem echo (s : Preserved t D.u R x y) (k : Kept t D R y z)
    (l : Recalled t D.u R z v) (wide : 128≤header t)
    (room : vault t D.u+spanShadow D.u≤R) : Echo t D R x v := by
  have lo := baseLo t D wide
  refine ⟨⟨y,s,k.chain ⟨l.protect wide,?_⟩⟩,?_⟩
  · intro i b a
    exact l.keep _ (by omega) (by unfold mark;omega)
  intro i b a
  let j := i-mark D.u.n R
  have eq : i=mark D.u.n R+j := by unfold j;omega
  have ok : j<spanShadow D.u := by omega
  rw [eq,l.wrote _ ok,k.tape _ (by omega) (by omega),s.wrote _ ok]

theorem Echo.plan (b : Echo t D R x y) (wide : 128≤header t) (room : vault t D.u+spanShadow D.u≤R)
    (m : Plan t D R a x) : Plan t D R a y := by
  obtain ⟨z,s,k⟩ := b.saved
  have h := s.plan wide room m
  have a₀ := h.arena
  have g := k.toProtected.mask a₀
  have lo := baseLo t D wide
  have high := PortScanArena.below t D.u
  have ord := PortScanArena.order t D.u
  have lim := a₀.above
  refine ⟨k.arena a₀,g.space h.space ((k.strong a₀.above).2.1.trans h.space.dim),
    (k.idx _ (.inl (by decide)) (by omega) (by omega)).trans h.dim,
    g.encoded h.sides,h.layout,?_,h.payload.small,?_⟩
  · intro i live
    have hi := PortRole.labelBound D _ (m.layout.symm.subset live)
    rw [b.back _ (by unfold PortRole.bank mark;omega) (by unfold PortRole.bank mark spanShadow physical;omega)]
    exact m.words i live
  intro i live
  have hi := (h.payload.small _ live).2
  unfold Item
  rw [k.tape _ (by unfold ptr;omega) (by omega),
    k.tape _ (by unfold ptr;omega) hi,k.val _ (by unfold ptr;omega) (by omega),
    k.val _ (by unfold ptr;omega) hi]
  exact h.payload.read i live

theorem Echo.signed (b : Echo t D R x y) (m : Plan t D R a x) (wide : 128≤header t)
    (h : Signed D x) : Signed D y := by
  obtain ⟨z,s,k⟩ := b.saved
  exact k.toProtected.signed (s.arena wide m.arena) (s.signed h)

theorem Witness.reload (g : Witness prior z e) (a : Arena t D.u (x.index 2) z)
    (wide : 128≤header t) (l : Recalled t D.u (x.index 2) z v) : Witness prior v e := by
  have lo := PortScanArena.below t D.u
  have start := a.above
  have k (i) (u : i=101 ∨ i=106 ∨ i=107) : v.index i=z.index i :=
    l.keep _ (by omega) (by unfold mark;omega)
  refine ⟨?_,(congrFun l.field _).trans g.nonzero,?_,by rw [k _ (by decide)];exact g.high⟩
  · rw [PortClockShift.pair,k _ (by decide),k _ (by decide)];exact g.pair
  rw [k _ (by decide),PortIndexPacket.price,l.val]
  exact g.due

def rewind (t : Table) := (save t ;;ₚ watch t) ;;ₚ load t

def allowance (prior : Request t price D x) :=
  (58*D.N+6*(FiveScan.reads prior.task+1))*packet t D.u.n

theorem rewindRun (h : Plan t D (x.index 2) prior.desk y) (m : Memory t D y)
    (wide : 128≤header t) (room : vault t D.u+spanShadow D.u≤x.index 2)
    (won : (FiveScan.run prior.task).winner=some e) :
    ∃ z, Runs D.sc D.u (rewind t) y z (allowance prior) ∧ Witness prior z e ∧
      Echo t D (x.index 2) y z := by
  obtain ⟨a,r,s⟩ := saveRun D.sc wide h.space h.arena room
  have now := s.plan wide room h
  have mem : Memory t D a := ⟨now.space,s.buffer wide h.arena room m.buffer⟩
  obtain ⟨b,j,out,k⟩ := watchRun now mem wide won
  have read := mem.protect now.arena k.toProtected
  have ar := k.arena now.arena
  obtain ⟨z,u,l⟩ := loadRun D.sc wide read.space ar room
  refine ⟨z,((r.seq j).seq u).mono ?_,out.reload ar wide l,echo s k l wide room⟩
  have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  change 582*D.N+57+budget prior+(582*D.N+57)≤_
  unfold budget allowance
  rw [Nat.add_mul (58*D.N),Nat.add_mul (40*D.N),Nat.mul_assoc 40,Nat.mul_assoc 58]
  omega

#print axioms rewindRun
#print axioms Echo.plan
end PortAtlas
