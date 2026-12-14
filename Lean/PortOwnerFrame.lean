import PortOwnerDisclose
import PortOwnerAdvance
/-! Persistent release ownership stack and exact control aperture. One high pointer and two quadratic arrays are isolated from signed price motion and the capped scan. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files
open PortGauge.Trim.Yard.Files.Repair (Progress clearOf)


def crowns (V N : Nat) := atlas V N+N
def Fence (N R V i : Nat) := i=index R N ∨ i=index R N+1 ∨ V+6*(N*N)≤i ∧ i<V+8*(N*N)

structure Cached (x : Ctrl F P) (N R V : Nat) (w : Books P) : Prop extends Floor x N R V w where
  door : x.index (index R N+1)=V+8*(N*N)
  tips : ∀i<N,x.index (crowns V N+i)=code ((headKey w i).map (bud w))

omit [Field F] [DecidableEq F] in
theorem Floor.keep (b : Floor x N R V w) (bound : ∀k∈w.cs,(w.link k).1<N)
    (same : ∀i,Fence N R V i→y.index i=x.index i) : Floor y N R V w := by
  refine ⟨⟨(same _ (.inl rfl)).trans b.start,?_⟩,?_⟩
  · intro i h
    have s:=Nat.le_mul_of_pos_right N (show 0<N by omega)
    rw [same _ (.inr (.inr (by unfold atlas;omega))),b.rows _ h]
  intro k mk i hi
  have u:=layer.high (bound k mk) V
  unfold atlas layer at u
  rw [same _ (.inr (.inr (by unfold layer;omega)))]
  exact b.cells _ mk i hi

omit [Field F] [DecidableEq F] in
theorem Cached.keep (bn : 2≤N) (b : Cached x N R V w) (bound : ∀k∈w.cs,(w.link k).1<N)
    (same : ∀i,Fence N R V i→y.index i=x.index i) : Cached y N R V w := by
  refine ⟨b.toFloor.keep bound same,(same _ (.inr (.inl rfl))).trans b.door,?_⟩
  intro i hi
  have hh:=Nat.mul_le_mul_left N bn
  rw [same _ (.inr (.inr (by unfold crowns atlas;omega))),b.tips _ hi]


omit [Field F] [DecidableEq F] in
theorem Floor.rebook (b : Floor x N R V w) (keys : v.cs=w.cs) (ls : v.link=w.link)
    (tags : v.sets=w.sets) : Floor x N R V v := by
  refine ⟨b.toBase,?_⟩
  intro k mk i hi
  have ch (j : Nat) : Child v j k ↔ Child w j k := by
    constructor
    · intro z
      exact ⟨keys ▸ z.key,z.ne,tags ▸ z.below,
        fun l ml jl lk=>z.direct l (keys.symm ▸ ml) (tags.symm ▸ jl) (tags.symm ▸ lk)⟩
    intro z
    exact ⟨keys.symm ▸ z.key,z.ne,tags.symm ▸ z.below,
      fun l ml jl lk=>z.direct l (keys ▸ ml) (tags ▸ jl) (tags ▸ lk)⟩
  have bd : bud v=bud w := by funext j; simp only [bud,tags,ls]
  have cabinEq : cabin v=cabin w := by funext j i;rw [cabin,cabin,tags,bd]
  rw [ls]
  have r:=b.cells k (keys ▸ mk) i hi
  refine ⟨?_,?_⟩
  · intro j h e
    rw [cabinEq] at e
    rw [bd]
    exact r.hit j ((ch j).mp h) e
  intro p
  obtain ⟨j,h,e⟩:=r.origin p
  exact ⟨j,(ch j).mpr h,by rw [cabinEq];exact e⟩

omit [Field F] [DecidableEq F] in
theorem Cached.rebook (b : Cached x N R V w) (keys : v.cs=w.cs) (ls : v.link=w.link)
    (tags : v.sets=w.sets) : Cached x N R V v := by
  refine ⟨b.toFloor.rebook keys ls tags,b.door,?_⟩
  intro i hi
  have bd : bud v=bud w := by funext j; simp only [bud,tags,ls]
  rw [headKey,keys,bd]
  simpa only [headKey,cabin,bd,tags] using b.tips i hi

variable [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {δ : Lex P} {S : FiveStore.Store F} {r : PortRoster.Roster} {f past : Nat→Nat}

theorem kept (p : Progress t u R x y S r w d ds f past δ)
    (i : Nat) (fence : Fence (physical u.n) R (vault u.n R) i) :
    y.index i=x.index i := by
  obtain ⟨z,e,b,_,m⟩:=p.trace
  have short:=b.space.length
  have pos:=b.space.nonzero
  have high:=b.space.upper
  have mul:=Nat.mul_le_mul_left (physical u.n) pos
  rw [Nat.mul_comm (physical u.n) 64] at mul
  unfold Fence index at fence
  refine (m.fixed i ⟨by omega,?_,?_⟩ (by omega)).trans (e.keep _ ?_)
  · rw [b.control.null];unfold zeroCell;omega
  · rw [b.control.dst,b.control.last];unfold out;omega
  unfold clearOf Repair.flags zeroCell
  omega

theorem Cached.advanced (b : Cached x (physical u.n) R (vault u.n R) w)
    (p : Progress t u R x y S r w d ds f past δ) (a : Desk F P) (ms : Nat→Option Nat) :
    Cached y (physical u.n) R (vault u.n R) (w.tick a ms δ) := by
  have r : Cached y (physical u.n) R (vault u.n R) w :=
    b.keep (by have :=p.ready.bank.space.nonzero;omega) p.ready.bank.link (kept p)
  exact r.rebook rfl rfl rfl

theorem Floor.advanced (b : Floor x (physical u.n) R (vault u.n R) w)
    (p : Progress t u R x y S r w d ds f past δ) (a : Desk F P) (ms : Nat→Option Nat) :
    Floor y (physical u.n) R (vault u.n R) (w.tick a ms δ) := by
  have r : Floor y (physical u.n) R (vault u.n R) w :=
    b.keep p.ready.bank.link (kept p)
  exact r.rebook rfl rfl rfl

#print axioms Cached.advanced
#print axioms Floor.advanced

end PortOwnerView

