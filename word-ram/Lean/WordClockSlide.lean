
import WordClockArm
import WordClockCursor
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}

theorem Armed.kept (a:Armed C B X t N D₀ n base p q σ)
    (e:Cuts.Frame σ τ) (low:Small b 26) :
    Armed C B X t N D₀ n base p q τ:= by
  obtain ⟨parked,hi,root,ptr,zero,up,right,adv⟩:=a
  have stay (i:Nat) (h:i≤26) (d:i≠6) (f:i≠7):index τ i=index σ i:=
    e.keep _ (low.down h) d f
  refine ⟨?_,fun i h sm=>(e.keep _ sm (by omega) (by omega)).trans (hi i h sm),
    (stay _ (by decide) (by decide) (by decide)).trans root,
    (stay _ (by decide) (by decide) (by decide)).trans ptr,
    (stay _ (by decide) (by decide) (by decide)).trans zero,
    (stay _ (by decide) (by decide) (by decide)).trans up,
    (stay _ (by decide) (by decide) (by decide)).trans right,
    (stay _ (by decide) (by decide) (by decide)).trans adv⟩
  refine ⟨?_,e.data.trans parked.data,e.out.trans parked.out,?_,?_,
    (stay _ (by decide) (by decide) (by decide)).trans parked.count⟩
  · exact fun i h g y=>(e.keep _ h (by omega) (by omega)).trans (parked.fixed _ h g y)
  · intro i h g;rw [e.keep _ h (by omega) (by omega)]
    exact parked.low _ h g
  exact fun i h d=>(stay _ (by omega) (by omega) (by omega)).trans (parked.saved _ h d)

structure Window (X:Tape F) (q line slot cut arg:Nat) (xs:List Nat)
    (colorAt J names:Nat→Nat) : Prop where
  big:27≤line
  head:X.ix (q+2)=Cycle.loc line slot
  mark:X.ix (q+3)=Cycle.loc line cut
  key:X.ix (q+4)=arg
  bound:cut≤xs.length
  cells:∀p i,xs[p]?=some i→
    X.ix (Cycle.loc line p)=colorAt i ∧
    X.ix (Cycle.loc line p+1)=Cycle.loc line (J p) ∧
    X.ix (Cycle.loc line p+2)=names i

theorem Window.ready (a:Window X q line slot cut arg xs colorAt J names)
    (cap:Small b (Cycle.loc line xs.length))
    (high:∀i,27≤i→Small b i→index σ i=X.ix i) :
    Cycle.Array σ line xs colorAt J names := by
  have min:=a.big
  refine ⟨by omega,cap,?_⟩
  intro z i eq
  have :=(List.getElem?_eq_some_iff.mp eq).choose
  unfold Cycle.loc at *
  rw [high _ (by omega) (cap.down (by omega)),high _ (by omega) (cap.down (by omega)),
    high _ (by omega) (cap.down (by omega))]
  exact a.cells z i eq

theorem proceed (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (L:Site prog code miss pc) (path:Lines b pc (Cycle.code pc win fail) prog)
    (s:Start prog u (pack B X miss) n) (room:Small b (n+24))
    (low:Small b 26) (sw:Small b win) (sf:Small b fail)
    (free:27≤X.ix (StencilPort.header t+1)) (link:Linked X base p q)
    (a:Window X q line slot cut arg xs colorAt J names)
    (cap:Small b (Cycle.loc line xs.length)) :
    ∃τ fee, Run C (env C u weights) prog (state C H (pack B X miss))
      (.step ⟨τ,H⟩) fee ∧ fee≤36 ∧
      Armed C B X t N D₀ (n+24) base p q τ ∧
      Cycle.result τ line win fail names (Cuts.pop xs colorAt J arg cut slot) := by
  obtain ⟨σ,g,fresh,paid,ready,c,h,e,d⟩:=arm (N:=N) (D₀:=D₀) sc C weights H L s room free
    (path.cap.down (Nat.le_add_right _ _)) link
  obtain ⟨τ,i,advance,cur,kept,fee⟩:=Cycle.cursor (C:=C) (I:=env C u weights) (H:=H)
    path ready (a.ready cap c.high) a.bound (h.trans a.head) (e.trans a.mark) (d.trans a.key) sf sw
  exact ⟨τ,_,fresh.append advance,by omega,c.kept kept low,cur⟩

#print axioms proceed
end Reseat
end Repair
end WordRAM.FieldCPU
