import PortScanMeta
import PortScanRecipe

/-! Protected search arena. Jump first, then perform one genuine dense
rebuild from the old matrix and realign its indices above the reserved
band. Only the aggregate old caller prefix is preserved. Therefore the
new band is writable without aliasing the live dictionary. -/
namespace PortScanArena
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched hop jumped hopRun)
open PortBill (physical)
open PortFreshBank (top base cap Space before)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat}


open PortScanMeta (Saved Launched)
open PortScanGrow (capacity)
open FiveBound (width)
open RollKernel (Recipe)

def limit (n R : Nat) := R+capacity (physical n) (width n)
def key (t : Table) (n : Nat) := directory t n+64*n*9

theorem below (t : Table) (u : Input F P) :
    header t+8≤directory t u.n ∧ directory t u.n≤key t u.n ∧
    key t u.n+2=archive t u.n ∧ key t u.n≤top t u := by
  have h := (PortRoster.regions t u).terminal
  unfold StencilPivotCursor.key at h
  have k := before t u
  unfold top key
  have g : header t+8≤directory t u.n := by unfold directory;omega
  omega

structure Arena (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop where
  above : top t u+8≤R
  safe : limit u.n R≤x.index (header t+1)
  first : x.index (top t u)=R
  last : x.index (top t u+1)=limit u.n R

structure Frame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀ i, key t u.n≤i → i<top t u → y.index i=x.index i
  field : ∀ i, RollRoute.reserve t≤i → i<x.index (header t+1) → y.field i=x.field i
  val : y.value=x.value
  res : y.result=x.result

def lift (c : StencilCode.Cmd) : Cmd := ⟨StencilCode.size c,StencilCode.emit c,StencilCode.length c⟩

variable {k : Nat} (a : Recipe .rect (2*k) (4*k+1))

def cmd := PortScanMeta.cmd a.tab ;;ₚ lift (StencilBufferIO.flush a)
def fee (n : Nat) := PortScanMeta.cost (physical n) (width n)+StencilBufferIO.fee a (physical n)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {s : FiveStore.Store F}


theorem liftRun (sc : Scalars P) (u : Input F P) {c : StencilCode.Cmd}
    {z : RollCode.Tape F} {j : Nat} (e : StencilCode.Runs c (tape x) z j) :
    Runs sc u (lift c) x (RollCode.pack x z x.pc) j := by
  intro pre post
  obtain ⟨r,m,b⟩ := StencilCode.bounded sc u e x pre post
  exact ⟨r,b,m⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem raises (m : Launched t u w x y) :
    PortScanFlush.Moved (directory t u.n) (tape x) (tape y) := by
  have := below t u
  have := before t u
  exact ⟨by change x.index 2≤y.index 2;rw [m.jump];omega,
    fun i b h=>m.fixed i b (by omega) (by omega),m.field⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem baseLimit (b : Buffer t s N w (directory t u.n) (tape x)) :
    x.index (header t+1)≤x.index 2 := by
  have a := b.live.order.base
  have c := b.live.order.left
  have d := b.live.order.right
  have e := b.live.factors.leftSpace
  simp only [tape] at a c d e
  omega

theorem run (sc : Scalars P) (h : Space a.tab u x)
    (pad : top a.tab u+8≤x.index (header a.tab+1))
    (b : Buffer a.tab s (physical u.n) (width u.n) (directory a.tab u.n) (tape x)) :
    ∃ y, Runs sc u (cmd a) x y (fee a u.n) ∧
      Buffer a.tab (FiveStore.reset s) (physical u.n) (width u.n) (directory a.tab u.n) (tape y) ∧
      Arena a.tab u (x.index 2) y ∧ Frame a.tab u x y ∧ y.index (top a.tab u+2)=x.index 2 := by
  obtain ⟨v,e,g⟩ := PortScanMeta.run sc h b.live.factors.dim b.live.factors.inner
  have mid : width u.n≤TensorAVZ.middle .rect (physical u.n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by unfold physical;omega) (FiveBound.width_cover _))
  obtain ⟨z,j,l,f,safe⟩ := PortScanFlush.run a mid b (raises g)
  have lead := liftRun sc u (x:=v) j
  have lo := below a.tab u
  have hi := before a.tab u
  have p : v.index (header a.tab+1)=x.index (header a.tab+1) :=
    g.fixed _ (by omega) (by omega) (by omega)
  have move (i : Nat) (a1 : key a.tab u.n≤i) (a2 : i<top a.tab u+8) :
      z.ix i=v.index i := f.free _ a1 (by change i<v.index _;omega)
  have endEq : v.index 2=limit u.n (x.index 2) := g.jump
  have base := baseLimit b
  change v.index 2≤z.ix _ at safe
  refine ⟨_,e.seq lead,l,⟨Nat.le_trans pad base,?_,?_,?_⟩,⟨?_,?_,?_,g.val,g.res⟩,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq endEq.symm) safe
  · exact (move _ (by omega) (by omega)).trans g.saved.first
  · exact ((move _ (by omega) (by omega)).trans g.saved.last).trans endEq
  · exact Nat.le_trans (Nat.le_of_eq p.symm) f.base
  · intro i low high
    exact (move i low (by omega)).trans (g.fixed _ (by omega) (by omega) (.inl high))
  · intro i low high
    exact (f.keep _ low (by change i<v.index _;omega)).trans (congrFun g.field i)
  · exact (move _ (by omega) (by omega)).trans g.saved.cursor

theorem initial (sc : Scalars P) (h : Space a.tab u x)
    (pad : top a.tab u+8≤x.index (header a.tab+1)) {M : FiveStore.Mat F}
    (b : Buffer a.tab (FiveStore.initial M) (physical u.n) (width u.n) (directory a.tab u.n) (tape x)) :
    ∃ y, Runs sc u (cmd a) x y (fee a u.n) ∧
      Buffer a.tab (FiveStore.initial M) (physical u.n) (width u.n) (directory a.tab u.n) (tape y) ∧
      Arena a.tab u (x.index 2) y ∧ Frame a.tab u x y ∧ y.index (top a.tab u+2)=x.index 2 := by
  have g := run a sc h pad b
  rw [FiveStore.reset,FiveStore.initial_exact] at g
  exact g

theorem charged (hn : 0<n) :
    fee a n ≤ 1210*(physical n*physical n*width n)+StencilBufferIO.fee a (physical n) := by
  unfold fee
  refine Nat.add_le_add ?_ (Nat.le_refl _)
  have h : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have w := FiveBound.width_pos hn
  have f := PortScanGrow.charged h w
  have u := Nat.le_mul_of_pos_right (physical n) h
  have v := Nat.le_mul_of_pos_right (physical n*physical n) w
  unfold PortScanMeta.cost PortScanMeta.fee
  omega

#print axioms initial
#print axioms charged
end PortScanArena

