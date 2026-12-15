import PortArmSwept
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Retire both descriptor slots on each absorbed donor.  The terminal
claim shrinks even when a rebuild occurs between the two removals. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned Rules)
open ForestLine.Executable (Desk Frontline Shelf Book Cutout)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
namespace Evict
open ForestLine.Executable.Desk (Response)
variable {keys : List Nat} {c : Cutout} {tag : Nat→Option Nat} {v w : Nat}

def donors (a : Desk F P) (tag : Nat→Option Nat) (c : Cutout) :=
  (c.keys a.s.g.block).filterMap tag

def Stable (a : Desk F P) (tag : Nat→Option Nat) : Rules :=
  fun i d => i∈a.shelf.axes ∧ owns a tag i d

theorem paired (m : Present a store) (h : Owned store (owns a tag)) :
    Owned store (Stable a tag) :=
  ⟨fun i d f c=>⟨m.left i d f c,h.left i d f c⟩,
    fun i d f c=>⟨m.right i d f c,h.right i d f c⟩⟩

theorem split (h : Owned store (Stable a tag)) :
    Present a store ∧ Owned store (owns a tag) :=
  ⟨h.mono (fun _ _ g=>g.1),h.mono (fun _ _ g=>g.2)⟩

theorem bound (a : Desk F P) (tag : Nat→Option Nat) (c : Cutout) :
    (donors a tag c).length≤(c.keys a.s.g.block).length :=
  List.length_filterMap_le (f:=tag) _

variable [Field F] [DecidableEq F]

inductive Trace (w : Nat) : Store F → List Nat → Store F → Nat → Prop where
  | stop (s : Store F) : Trace w s [] s 0
  | next {s mid z out : Store F} {d j₁ j₂ k : Nat} {ds : List Nat}
      (row : tick w s (.retireRow d)=some (mid,j₁))
      (col : tick w mid (.retireCol d)=some (z,j₂))
      (tail : Trace w z ds out k) : Trace w s (d::ds) out (j₁+j₂+k)

theorem trace (w : Nat) (s : Store F) (ds : List Nat) :
    ∃ post j, Trace w s ds post j := by
  induction ds generalizing s with
  | nil => exact ⟨_,_,.stop _⟩
  | cons d ds ih =>
    let y := FiveStoreBudget.rotate w (FiveStore.retireRow s d)
    let z := FiveStoreBudget.rotate w (FiveStore.retireCol y.1 d)
    obtain ⟨post,j,h⟩ := ih z.1
    exact ⟨_,_,.next (mid:=y.1) (j₁:=y.2) (j₂:=z.2) rfl rfl h⟩

theorem Trace.effect (h : Trace w store keys post j) {orig final : Rules}
    (own : Owned store orig) (sub : ∀ i d,orig i d→d∉keys→final i d) :
    Owned post final ∧ eval post=eval store ∧ j*w+width post≤width store+2*keys.length := by
  induction h generalizing orig with
  | stop =>
    exact ⟨own.mono (fun i d p=>sub _ _ p (by simp)),rfl,by simp⟩
  | @next s mid z out d a b k ds row col _ ih =>
    obtain ⟨own',eq,fee⟩ := own.twice (b:=fun i e=>orig i e ∧ e≠d)
      (fun _ _ p q=>⟨p,q⟩) row col
    obtain ⟨fin,eq',fee'⟩ := ih own' (fun i e c u=>sub i e c.1
      (fun m=>(List.mem_cons.mp m).elim c.2 u))
    refine ⟨fin,eq'.trans eq,?_⟩
    rw [Nat.add_mul,List.length_cons];omega

variable [IntModule P] [LE P]

omit [DecidableEq F] in
theorem inactive (fresh : a.shelf.Fresh (a.tag c v b)) (plan : a.s.Plan c v b)
    (h : Stable a tag i d) (safe : d∉donors a tag c) :
    Stable (a.clip c v b) (Response.fuse.next a c b tag) i d := by
  have off : ¬a.s.activeKey c (a.s.g.block i) := fun m=>
    safe (List.mem_filterMap.mpr ⟨_,m,h.2.2⟩)
  refine ⟨Shelf.axisRead.mpr (.inl h.1),h.2.1,?_⟩
  rw [(Band.untouched (mark:=tag) fresh plan h.1 off).1,Band.retained plan off]
  exact h.2.2

theorem postFold (fresh : a.shelf.Fresh (a.tag c v b)) (plan : a.s.Plan c v b)
    (own : Owned store (Stable a tag))
    (h : Trace w store (donors a tag c) post j) :
    Owned post (Stable (a.clip c v b) (Response.fuse.next a c b tag)) ∧
      eval post=eval store ∧ j*w+width post≤width store+2*(donors a tag c).length :=
  h.effect own (fun _ _=>inactive fresh plan)

omit [IntModule P] [LE P] in
theorem insert {x y : FiveStore.Vec F}
    (own : Owned store (Stable a tag))
    (h : tick w store (.rank x y)=some (post,j)) :
    Owned post (Stable a tag) := own.rank h

#print axioms trace
#print axioms Trace.effect
#print axioms postFold
#print axioms insert
end Evict
end PortChart.Exit.Sweeper
