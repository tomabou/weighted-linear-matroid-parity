import PortChartGaugePolishStart

/-! The complete cleanup program from resident pointers, without an annotated pivot-sequence premise beyond ParityPeelPass.legal. The two traversal lengths may both be zero. -/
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

open Reroll (control)
open ParityPeelMixed (program)
variable {os ns : List (Gate Nat)}

structure Bundle (t : Table) (u : Input F P) (M A B J : Nat) (x : Ctrl F P)
    (os ns : List (Gate Nat)) : Prop where
  gap : Gap t u M A x
  lo : key t u.n+2≤control t u.n
  room : control t u.n+13≤M ∨ (M+physical u.n≤control t u.n ∧ control t u.n+13≤A)
  start : x.index (control t u.n)=J
  stop : x.index (control t u.n+1)=J+7*ns.length
  old : x.index (control t u.n+2)=B
  step : J=B+7*os.length
  first : list (physical u.n) M A x J ns
  earlier : list (physical u.n) M A x B os

theorem Bundle.move (h : Bundle t u M A B J x os ns) (f : Fence t u M A x y) :
    Bundle t u M A B J y os ns := by
  have l := h.lo
  have m := h.room
  have a := h.gap.hi
  have eq (k : Nat) (e : k≤2) :
      y.index (control t u.n+k)=x.index (control t u.n+k) := f.keep _ (by omega) (by omega) (by omega)
  exact ⟨f.gap h.gap,l,m,(eq 0 (by decide)).trans h.start,(eq 1 (by decide)).trans h.stop,
    (eq 2 (by decide)).trans h.old,h.step,h.first.move (f.still h.gap),h.earlier.move (f.still h.gap)⟩

def command (a : Recipe .rect (2*l) (4*l+1)) :=
  (beginAt a.tab 0 ;;ₚ fwd a) ;;ₚ (beginAt a.tab 1 ;;ₚ revs a)

def fee (a : Recipe .rect (2*l) (4*l+1)) (n count j : Nat) := 2*startFee n+amount a n count j+2

variable [Field F]
theorem splitLegal (ok : ParityPeelPass.legal mat (os++ns)) :
    ParityPeelPass.legal mat os ∧ ParityPeelPass.legal (ParityPeelPass.run mat os) ns := by
  induction os generalizing mat with
  | nil => exact ⟨trivial,ok⟩
  | cons p ps ih =>
    obtain ⟨l,r⟩ := ih ok.2
    exact ⟨⟨ok.1,l⟩,r⟩

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem run (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (c : Bundle a.tab u M A B J x os ns) (b : Live a.tab u s x)
    (ok : ParityPeelPass.legal (eval s) (program os ns)) :
    ∃ y s₂ j,Runs sc u (command a) x y (fee a u.n (os.length+2*ns.length) j) ∧
      eval s₂=ParityPeelPass.run (eval s) (program os ns) ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+2*(os.length+2*ns.length) ∧
      Fence a.tab u M A x y ∧ Live a.tab u s₂ y := by
  obtain ⟨first,second⟩ := splitLegal (os:=ns) (ns:=(os++ns).reverse) ok
  obtain ⟨v,p,f,r⟩ := beginRun sc 0 (by decide) c.gap b c.start c.stop
  obtain ⟨w,s₁,i,q,eq,e,g,l⟩ := forward a sc r (c.move f).first first
  have phase := f.trans (fenced g)
  have here := c.move phase
  have mark : w.index (control a.tab u.n+1)=B+7*(os++ns).reverse.length := by
    rw [here.stop,here.step,List.length_reverse,List.length_append];omega
  obtain ⟨z,p₁,d,r₁⟩ := beginRun sc 1 (by decide) here.gap l.live mark here.old
  have cards := c.move (phase.trans d)
  have all : list (physical u.n) M A z B (os++ns).reverse.reverse := by
    rw [List.reverse_reverse]
    exact cards.earlier.append (by rw [←cards.step];exact cards.first)
  obtain ⟨y,s₂,j,q₁,out,e₁,g₁,l₁⟩ := backward a sc r₁ all (by rw [eq];exact second)
  refine ⟨y,s₂,i+j,((p.seq q).seq (p₁.seq q₁)).mono ?_,?_,?_,
    (phase.trans d).trans (fenced g₁),l₁.live⟩
  · have sum : os.length+2*ns.length=ns.length+(os++ns).reverse.length := by
      rw [List.length_reverse,List.length_append];omega
    rw [fee,sum,amount_add];omega
  · rw [out,eq,program,ParityPeelPass.append]
  rw [Nat.add_mul];rw [List.length_reverse,List.length_append] at e₁;omega

#print axioms run
end Polish
end PortGauge
