import StencilTwinPair
import PortChartGaugePrepare
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Card format shared by the before-pivot masked copy and the
after-pivot normalization. The card stores the actual interior
membership bits, not the transformed signed selector. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

def tip (p : Gate Nat) := if p.tipRow then p.row else p.col
def bud (p : Gate Nat) := if p.tipRow then p.col else p.row
def inside (p : Gate Nat) := flags p.mark (!p.tipRow)
def target (col : Bool) (p : Gate Nat) := if col then p.row else p.col
def donor (col : Bool) (a : Tags Nat) (m : Nat→Nat) (p : Gate Nat) :=
  if col then m (a.src p.row) else a.src p.row

theorem inside_eq (p : Gate Nat) (i : Nat) :
    inside p i=true ↔ ParityPeelPass.inside p i := by
  cases h : p.tipRow <;> cases v : p.mark i <;>
    simp [inside,flags,ParityPeelPass.inside,h,v]

theorem restored (p : Gate Nat) : flags (inside p) (!p.tipRow) = p.mark := by
  funext i
  unfold inside flags
  cases p.tipRow <;> simp

structure Card (N M A : Nat) (x : Ctrl F P) (a : Tags Nat) (m : Nat→Nat)
    (p : Gate Nat) (J : Nat) : Prop where
  low : M+N≤J
  high : J+7≤A
  tip : x.index J=PortTwin.tip p
  bud : x.index (J+1)=PortTwin.bud p
  mode : x.index (J+2)=(!p.tipRow).toNat
  first : M+N≤x.index (J+3)
  last : x.index (J+3)+N≤A
  source : ∀i<N,x.index (x.index (J+3)+i)=(inside p i).toNat
  origin : x.index (J+4)=a.src p.row
  image : x.index (J+5)=m (a.src p.row)
  scratch : x.index (J+6)=M
  fromRow : a.src p.row<N
  fromCol : m (a.src p.row)<N
  toRow : p.col<N
  toCol : p.row<N

theorem Card.keep (c : Card N M A x a m p J) (g : Still (M+N) A x y) :
    Card N M A y a m p J := by
  have lo := c.low
  have hi := c.high
  have b := c.first
  have e := c.last
  have same (k : Nat) (h : k<7) : y.index (J+k)=x.index (J+k) := g.ix _ (by omega) (by omega)
  refine ⟨lo,hi,(same 0 (by decide)).trans c.tip,(same 1 (by decide)).trans c.bud,
    (same 2 (by decide)).trans c.mode,?_,?_,?_,(same 4 (by decide)).trans c.origin,
    (same 5 (by decide)).trans c.image,(same 6 (by decide)).trans c.scratch,
    c.fromRow,c.fromCol,c.toRow,c.toCol⟩
  · rw [same 3 (by decide)];exact b
  · rw [same 3 (by decide)];exact e
  intro i h
  rw [same 3 (by decide),g.ix _ (by omega) (by omega),c.source _ h]

theorem Card.sourceOf (c : Card N M A x a m p J) (f : Focus x J)
    (lo : 49≤M) (dim : x.index 1=N) :
    Source M N (x.index (J+3)) (inside p) (!p.tipRow) x :=
  ⟨lo,c.first,dim,f.mode.trans c.mode,f.src,f.left.trans c.scratch,f.count,c.source⟩

structure Aligned (N : Nat) (a : Tags Nat) (m : Nat→Nat) (p : Gate Nat) (x : Ctrl F P) : Prop where
  bits : StencilClipLane.Bits (tape x) N p.mark
  tip : x.index 24=PortTwin.tip p
  bud : x.index 25=PortTwin.bud p
  mode : x.index 28=(!p.tipRow).toNat
  zero : x.index 29=0
  origin : x.index 30=a.src p.row
  image : x.index 36=m (a.src p.row)
  donor : ∀ col,PortTwin.donor col a m p<N
  target : ∀ col,PortTwin.target col p<N

theorem Card.aligned (c : Card N M A x a m p J) (f : Focus x J) (lo : 49≤M)
    (d : Copy M N (x.index (J+3)) (inside p) (!p.tipRow) x y N) :
    Aligned N a m p y := by
  have keep (i : Nat) (h : i<37) : y.index i=x.index i :=
    d.patch.keep i (.inl h) (.inl (by omega))
  have base : y.index 27=M := (keep 27 (by decide)).trans (f.mask.trans c.scratch)
  refine ⟨⟨by change 27≤y.index 27;omega,?_⟩,(keep 24 (by decide)).trans (f.tip.trans c.tip),
    (keep 25 (by decide)).trans (f.main.trans c.bud),(keep 28 (by decide)).trans (f.mode.trans c.mode),
    (keep 29 (by decide)).trans f.zero,(keep 30 (by decide)).trans (f.start.trans c.origin),
    (keep 36 (by decide)).trans (f.stop.trans c.image),?_,?_⟩
  · intro i h
    change y.index (y.index 27+i)=_
    rw [base,d.data _ h,restored]
  · intro col; cases col
    · exact c.fromRow
    exact c.fromCol
  intro col;cases col
  · exact c.toRow
  exact c.toCol

#print axioms restored
#print axioms Card.keep
#print axioms Card.aligned
end PortTwin

