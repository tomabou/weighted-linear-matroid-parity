import PortEpochFreshRange
import BoardChronicleWage
import PortFreshUntaken
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortPrefix (Book)
open PortController (grand)
open PortGauge.Reroll (control)
open BoardCalendar (Sample Log)
open PortLedger (cuts Record created)
open PortFreshPairs (demand)
open PortEpoch.Physical.Reader.Clean.Dawn (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V W : Book F P} {t : Table} {x y : Ctrl F P}
  {g : Awake t sc u V x} {E : Record} {label : Nat→Nat} {pts : List (Sample F P)}
  {l : Log F P} {xs : List Nat} {i j k n m : Nat}
open PortFreshBank (base top)
open PortScanArena (mark)
open PortRole (Duplex bank)
open PortGauge.Trim.Yard (vault facts)
open PortGauge.Reroll (controlFloor)
open PortEpoch.Physical.Reader.Clean (stripe)
open PortOuterDebit (put)
open PortUnary.Signed (instantaneous)
open PortPrefix (Extends size)
open RoundState.Rotor (Debit)
variable {lbl:Nat→Nat}

private theorem rouseFrame {R:Nat} (m:Duplex u.n R x y)
    (hn:0<u.n) (above:top t u+8≤R) (area:control t u.n+17≤R) :
    (∀i,base t u≤i→i<top t u→y.index i=x.index i) ∧
    (∀i,stripe u.n R≤i→y.index i=x.index i) ∧
    y.index (control t u.n+17)=x.index (control t u.n+17) := by
  have lo:=PortFreshBank.before t u
  have nonzero : 0<physical u.n:=Nat.mul_pos (by decide : 0<64) hn
  have low : ∀r,38≤r→r≤R→y.index r=x.index r := by
    intro r left right
    exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega)
  refine ⟨fun _ b c=>low _ (by omega) (by omega),?_,low _ (by have:=controlFloor t u.n;omega) area⟩
  have reach:=(facts hn).1
  have deep : R+281*physical u.n≤stripe u.n R:=by unfold stripe vault;omega
  exact fun _ l=>m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega)

theorem Resources.woke (p:Resources g E label pts l xs) (m:Duplex u.n g.R x y)
    (h:Awake t sc u (put V (instantaneous sc g l p.paid.same).shot) y)
    (new:AwakeBooked h E lbl (pts++[instantaneous sc g l p.paid.same]) (l.wake (g.X.line.pool j) i j))
    (eq:h.X=g.X.rise i j) (store:h.s=g.s) (ar:h.R=g.R) (num:h.num=g.num) :
    Resources h E lbl (pts++[instantaneous sc g l p.paid.same]) (l.wake (g.X.line.pool j) i j) xs := by
  have hn:=Nat.lt_of_lt_of_le p.stock.space.legal.1 p.stock.space.legal.2
  obtain ⟨mid,high,ptr⟩:=rouseFrame m hn g.file.plan.arena.above p.area
  refine ⟨new,⟨h.file.plan.space,p.stock.stored.keep mid,
    ⟨p.stock.stock.toReady.wake _ _ _,p.stock.stock.account⟩⟩,?_,?_,?_,?_,?_,m.res.trans p.empty,?_,?_⟩
  · rw [store];exact p.zero
  · rw [eq,num];exact p.slotted
  · rw [eq,store];exact p.present
  · rw [eq];exact PortCue.ActiveClaims.awake (s:=g.X.line) p.claims i j
  · rw [ar];exact p.area
  · rw [ar,eq]
    exact ⟨p.cold.toDense.move (fun _ l _=>high _ l),ptr.trans p.cold.pointer⟩
  · rw [eq]
    exact p.limit.subset (fun _ m=>m) (fun _ m=>m) rfl

theorem Resources.rouse (p:Resources g E label pts l xs)
    (no:g.X.line.desk.meet=none)
    (disc:g.X.line.desk.discover=some (i,j))
    (wide:128≤StencilPort.header t) (win:PortClockShift.pair x=(i,j)) (legal:u.Legal) :
    let clk:=instantaneous sc g l p.paid.same
    let W:=put V clk.shot
    let log:=l.wake (g.X.line.pool j) i j
    ∃y lbl, ∃h:Awake t sc u W y,
       Runs sc u (PortRouse.cmd t) x y (1334*physical u.n+246) ∧
       Account u.n W ∧ Extends V W ∧ size V<size W ∧ V.log.outer.length<W.log.outer.length ∧
       Resources h E lbl (pts++[clk]) log xs ∧ h.current.deficit=g.current.deficit ∧
       h.X=g.X.rise i j ∧ Debit g.ready E (g.X.rise i j) E .edit := by
  obtain ⟨y,lbl,h,run,m,acct,ext,strict,gain,new,deficit,_,_,eq,ss,ar,_,_,_,_,num,_,de⟩:=
    PortRouse.booked g p.paid no disc wide win legal
  exact ⟨y,lbl,h,run,acct,ext,strict,gain,p.woke m h new eq ss ar num,deficit,eq,de⟩

#print axioms Resources.woke
#print axioms Resources.rouse
end PortEpoch.Later

