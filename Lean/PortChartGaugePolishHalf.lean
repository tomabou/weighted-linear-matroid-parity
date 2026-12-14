import PortChartGaugePolishPrepare

/-! Execute a legal cleanup packet in either direction, deriving the rank factors from the current live chart. No assumption about earlier cache rotation or transient registers. -/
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

def prepare (col : Bool) := ((Deck.fields ;;ₚ choose) ;;ₚ Deck.copy) ;;ₚ disable col
def prepFee (N : Nat) := (19+5+(N*11+1))+(4*N+7)
def half (a : Recipe .rect (2*l) (4*l+1)) (col : Bool) :=
  (prepare col ;;ₚ PortGauge.cmd a) ;;ₚ steer a.tab
def halfFee (a : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  prepFee (physical n)+(PortGauge.amount a n j+2)+steerFee (physical n)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem prepareRun (sc : Scalars P) (col : Bool) (h : Cursor t u s M A J E x)
    (card : Card (physical u.n) M A x g J) :
    ∃ y, Runs sc u (prepare col) x y (prepFee (physical u.n)) ∧
      Changes t u M x y ∧ y.index (key t u.n)=x.index (key t u.n) ∧
      Inputs u (filter g col) col g.row g.col y := by
  have lo := h.gap.low
  have bnd := h.gap.lo
  obtain ⟨v,e,l,_,_,f⟩ := Deck.fieldsRun sc h.anchor (by have := card.low;omega)
  have change : Changes t u M x v := Deck.spare l
  have c := card.keep ((change.guard h.gap).still h.gap)
  have dim := (l.same 1 (by decide)).trans h.live.live.factors.dim
  obtain ⟨w,r,m,p,q⟩ := chooseRun sc u c f lo dim
  obtain ⟨z,op,d⟩ := Deck.copyRun sc u q
  obtain ⟨y,pay,final,step,a⟩ := disableRun sc col (p.afterCopy d) bnd
  have floor := Deck.floor t u.n
  refine ⟨y,((e.seq r).seq op).seq pay,
    ((change.trans (Deck.spare m)).trans d.patch.changes).trans final,?_,a⟩
  rw [step,d.patch.keep _ (by omega) (.inl (by omega)),m.same _ (by omega),l.same _ (by omega)]

theorem halfRun (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (col : Bool)
    (h : Cursor a.tab u s M A J E x) (c : Card (physical u.n) M A x g J)
    (ok : Pivot (eval s) g) :
    ∃ y s₁ j, Runs sc u (half a col) x y (halfFee a u.n j) ∧
      tick (width u.n) s (packet (eval s) g col)=some (s₁,j) ∧
      Guard a.tab u M A x y ∧ Cursor a.tab u s₁ M A J E y := by
  obtain ⟨v,p,hv,ptr,inp⟩ := prepareRun sc col h c
  have f := hv.guard h.gap
  have here := f.gap h.gap
  obtain ⟨w,s₁,j,r,op,d⟩ := PortGauge.run a sc (hv.buffer h.gap h.live) inp ⟨c.row,c.column,ok⟩
  obtain ⟨n,fixed⟩ := Deck.returned d here
  have saved := (h.saved.move h.gap f ptr).move here n fixed
  obtain ⟨y,q,last,post⟩ := PortTwin.loadCursor sc (n.gap here) d.buffer saved
  exact ⟨y,s₁,j,(p.seq r).seq q,op,(f.trans n).trans last,post⟩

theorem pairRun (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Cursor a.tab u s M A J E x) (c : Card (physical u.n) M A x g J)
    (ok : Pivot (eval s) g) :
    ∃ y s₂ i j, Runs sc u (half a false ;;ₚ half a true) x y (halfFee a u.n i+halfFee a u.n j) ∧
      eval s₂=ParityPeelPass.fix (eval s) g ∧
      (i+j)*width u.n+FiveStore.width s₂≤FiveStore.width s+2 ∧
      Guard a.tab u M A x y ∧ Cursor a.tab u s₂ M A J E y := by
  obtain ⟨v,s₁,i,p,op,f,l⟩ := halfRun a sc false h c ok
  have shape := (FiveStoreBudget.tick_spec op).1.trans (first _ _)
  have nonzero : Pivot (eval s₁) g := by rw [Pivot,shape,line];exact ok
  obtain ⟨y,s₂,j,q,step,r,post⟩ := halfRun a sc true l (c.keep (f.still h.gap)) nonzero
  refine ⟨y,s₂,i,j,p.seq q,?_,?_,f.trans r,post⟩
  · rw [(FiveStoreBudget.tick_spec step).1,shape,second]
  have l₁ := (FiveStoreBudget.tick_spec op).2.1
  have l₂ := (FiveStoreBudget.tick_spec step).2.1
  simp only [packet,PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] at l₁ l₂
  rw [Nat.add_mul];omega

#print axioms prepareRun
#print axioms halfRun
#print axioms pairRun
end Polish
end PortGauge
