import PortChartGaugePolish

/-! Read the actual seven-word resident gate card. Words +4,+5 may have expired after the augmentation copy. Only the interior mask, endpoints and scratch pointer are needed here. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

structure Card (N M A : Nat) (x : Ctrl F P) (g : Gate Nat) (J : Nat) : Prop where
  low : M+N≤J
  high : J+7≤A
  tip : x.index J=PortTwin.tip g
  bud : x.index (J+1)=PortTwin.bud g
  mode : x.index (J+2)=(!g.tipRow).toNat
  first : M+N≤x.index (J+3)
  last : x.index (J+3)+N≤A
  source : ∀i<N,x.index (x.index (J+3)+i)=(PortTwin.inside g i).toNat
  scratch : x.index (J+6)=M
  row : g.row<N
  column : g.col<N

theorem fromTwin {tags : ParityInstall.Tags Nat} {m : Nat→Nat}
    (c : PortTwin.Card N M A x tags m g J) : Card N M A x g J :=
  ⟨c.low,c.high,c.tip,c.bud,c.mode,c.first,c.last,c.source,c.scratch,c.toCol,c.toRow⟩

theorem Card.keep (c : Card N M A x g J) (h : Still (M+N) A x y) : Card N M A y g J := by
  have low := c.low
  have high := c.high
  have first := c.first
  have last := c.last
  have same (k : Nat) (a : k<7) : y.index (J+k)=x.index (J+k) := h.ix _ (by omega) (by omega)
  refine ⟨low,high,(same 0 (by decide)).trans c.tip,(same 1 (by decide)).trans c.bud,
    (same 2 (by decide)).trans c.mode,?_,?_,?_,(same 6 (by decide)).trans c.scratch,
    c.row,c.column⟩
  · rw [same 3 (by decide)];exact first
  · rw [same 3 (by decide)];exact last
  intro k hk
  rw [same 3 (by decide),h.ix _ (by omega) (by omega),c.source k hk]

structure Pick (N M : Nat) (x : Ctrl F P) (g : Gate Nat) : Prop where
  row : x.index 22=g.row
  column : x.index 23=g.col
  mask : x.index 27=M
  hi : 49≤M
  d : g.row<N
  r : g.col<N

structure Masked (N M : Nat) (x : Ctrl F P) (g : Gate Nat) : Prop extends Pick N M x g where
  bits : ∀i<N, x.index (M+i) = (!(g.mark i)).toNat

def pick (tipRow : Bool) : List Atom :=
  [.mov 22 (if tipRow then 24 else 25),.mov 23 (if tipRow then 25 else 24),.lit 28 tipRow.toNat]
def choose := fork (.le 28 29) (block (pick true)) (block (pick false))
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem chooseRun (sc : Scalars P) (u : Input F P) (c : Card N M A x g J)
    (f : Focus x J) (lo : 49≤M) (dim : x.index 1=N) :
    ∃ y,Runs sc u choose x y 5 ∧ Untouched x y 11 44 ∧ Pick N M y g ∧
      Source M N (x.index (J+3)) (PortTwin.inside g) g.tipRow y := by
  let y := after sc x (pick g.tipRow)
  have keep (i : Nat) (ok : i≠22 ∧ i≠23 ∧ i≠28) : y.index i=x.index i := by
    simp only [y,pick,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,?_,⟨fun _ h=>keep _ (by omega),rfl,rfl,rfl⟩,
    ⟨?_,?_,(keep 27 (by decide)).trans (f.mask.trans c.scratch),lo,c.row,c.column⟩,
    lo,c.first,(keep 1 (by decide)).trans dim,rfl,(keep 37 (by decide)).trans f.src,
    (keep 38 (by decide)).trans (f.left.trans c.scratch),(keep 39 (by decide)).trans f.count,?_⟩
  · unfold y choose
    cases e : g.tipRow
    · have ok : ¬test x (.le 28 29) := by rw [test,f.mode,c.mode,f.zero,e];decide
      exact Runs.no ok (straight sc u x (pick false)) (block (pick true))
    have ok : test x (.le 28 29) := by rw [test,f.mode,c.mode,f.zero,e];decide
    exact (Runs.yes ok (straight sc u x (pick true)) (block (pick false))).mono (by simp [pick])
  · cases e : g.tipRow <;> simp [y,pick,after,act,setI,put,f.tip,c.tip,f.main,c.bud,
      PortTwin.tip,PortTwin.bud,e]
  · cases e : g.tipRow <;> simp [y,pick,after,act,setI,put,f.tip,c.tip,f.main,c.bud,
      PortTwin.tip,PortTwin.bud,e]
  intro i h
  rw [keep _ (by have := c.first;omega),c.source _ h]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Pick.afterCopy (g₀ : Pick N M x g)
    (r : Copy M N R (PortTwin.inside g) g.tipRow x y N) : Masked N M y g := by
  have lo := g₀.hi
  have keep (i : Nat) (h : i<37) : y.index i=x.index i := r.patch.keep i (.inl h) (.inl (by omega))
  refine ⟨⟨(keep 22 (by decide)).trans g₀.row,(keep 23 (by decide)).trans g₀.column,
    (keep 27 (by decide)).trans g₀.mask,lo,g₀.d,g₀.r⟩,?_⟩
  intro i h
  rw [r.data i h]
  cases e : g.tipRow <;> simp [flags,PortTwin.inside,e]

#print axioms chooseRun
#print axioms Pick.afterCopy
end Polish
end PortGauge
