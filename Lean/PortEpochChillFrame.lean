import PortEpochChillOrigin
import PortDeepSeed
namespace PortEpoch.Later.Chill
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf Frontline)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open PortScanArena (Arena)
open PortGauge.Trim.Yard (vault Fenced allocate)
open PortChart.Exit (Books Harvest Mirror reserve graph)
open PortChart.Exit.Compact (capacity Indexed accounts)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortController (grand span)
open PortSeat (Restocked compact goods packed)
open PortLedger (Record cuts)
open BoardCalendar (Sample Log)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V W : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}
  {num past : Nat→Nat} {w : Books P}
  {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {bid:PortPivot.Bid} {h:Harvest F P}
  {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
  {b:Shelf F} {sheet:Sheet F P}
open PortFreshBank (Space Stored top before)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe)
open PortScanArena (mark limit)
open PortChart (archive extent positions queueBase flags)
open PortRole (bank)
open PortGauge.Trim.Yard (facts under)
open PortGauge.Trim.Yard.Files (rootCell mirror priceAt)
open PortGauge.Trim.Yard.Files.Repair (charged)
open PortArm.Donor (Tagged)
open PortRefresh (Plan)
open PortSeat (Locked Locator handle depot table)
open PortChart.Exit.Reopen (bud)
open PortFreshPairs (queue)
open PortBill (lines)
open PortBufferStart (blank)


structure Coarse (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) : Prop where
  same : ∀ i,(i<10 ∨ 48<i) → (i<PortFreshBank.base t u ∨ top t u≤i) →
    i≠control t u.n+17 →
    (i<PortStrips.base u.n R ∨ PortStrips.output u.n R≤i) →
    (i<stripe u.n R ∨ stripe u.n R+physical u.n≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Coarse.trans (h:Coarse t u R x y) (p:Coarse t u R y z) : Coarse t u R x z:=
  ⟨fun i a b c d e=>(p.same i a b c d e).trans (h.same i a b c d e),p.field.trans h.field,
   p.val.trans h.val,p.res.trans h.res⟩

theorem Coarse.boardFrame (f:PortStrips.Restart.Frame u.n R x y) :
    Coarse t u R x y:=⟨fun i a _ _ b _=>f.keep i a b,f.field,f.val,f.res⟩

theorem Coarse.cold (f:Cold.Frame t u R x y) :
    Coarse t u R x y:=⟨fun i a _ b _ c=>f.ix i a b c,f.field,f.val,f.res⟩

theorem Coarse.bankFrame (f:PortFreshBank.Frame t u x y) :
    Coarse t u R x y:=⟨fun i a b _ _ _=>f.same i (by omega) b,f.field,f.val,f.res⟩

theorem early (sp:Space t u x) : top t u+1<control t u.n+17 := by
  have hi:=sp.small
  have ok:=sp.legal
  unfold top PortFreshBank.base PortGauge.Reroll.control
  rw [PortFreshBank.available u sp.even, PortGauge.Deck.span]
  unfold extent positions queueBase flags archive physical
  omega

theorem Coarse.low (f:Coarse t u R x y) (sp:Space t u x) (ar:Arena t u R x)
    (i:Nat) (lo:i<10 ∨ 48<i) (hi:i<PortFreshBank.base t u ∨ i=top t u ∨ i=top t u+1) :
    y.index i=x.index i:=by
  have a:=early sp
  have p:PortFreshBank.base t u≤top t u:=by unfold top;omega
  have z:=ar.above
  exact f.same i lo (by omega) (by omega) (.inl (by unfold PortStrips.base;omega))
    (.inl (by unfold stripe vault;omega))

theorem Coarse.space (f:Coarse t u R x y) (sp:Space t u x) (ar:Arena t u R x) :
    Space t u y:=by
  have b:=before t u
  have g:=f.low sp ar
  have eq:=g (header t+1) (by omega) (by omega)
  exact ⟨⟨(g _ (by omega) (by omega)).trans sp.dim,(g _ (by omega) (by omega)).trans sp.pairs,
     sp.small,by rw [eq];exact sp.room⟩,(g _ (by omega) (by omega)).trans sp.rank,
     by rw [eq];exact sp.high,sp.even,sp.legal⟩

theorem Coarse.arena (f:Coarse t u R x y) (sp:Space t u x) (ar:Arena t u R x) :
    Arena t u R y:=by
  have b:=before t u
  have m:PortFreshBank.base t u≤top t u:=by unfold top;omega
  have g:=f.low sp ar
  exact ⟨ar.above,by rw [g (header t+1) (by omega) (by omega)];exact ar.safe,
    (g _ (by omega) (by omega)).trans ar.first,(g _ (by omega) (by omega)).trans ar.last⟩

theorem Coarse.encoded (f:Coarse t u R x y) (sp:Space t u x) (ar:Arena t u R x)
    (en:PortRoster.Encoded t u r x) : PortRoster.Encoded t u r y:=by
  have b:=PortRoster.bounds t u
  intro i hi
  exact (f.low sp ar _ (by omega) (.inl (by unfold PortFreshBank.base physical;omega))).trans (en i hi)

theorem Coarse.band (f:Coarse t u R x y) (pos:0<u.n) (ar:Arena t u R x)
    (floor:control t u.n+17≤R)
    (i:Nat) (lo:R+48*physical u.n≤i) (hi:i<stripe u.n R) : y.index i=x.index i:=by
  have b:=ar.above
  have n:64≤physical u.n:=by unfold physical;omega
  exact f.same _ (by omega) (by omega) (by omega) (.inr lo) (.inl hi)

theorem Coarse.home (f:Coarse t u R x y) (pos:0<u.n) (ar:Arena t u R x)
    (floor:control t u.n+17≤R) (i:Nat)
    (lo:vault u.n R≤i) (hi:i<vault u.n R+4*(physical u.n*physical u.n)) : y.index i=x.index i:=by
  have b:=(facts pos).1
  apply f.band pos ar floor _ _ hi
  unfold vault at lo
  omega

theorem Coarse.buffer (f:Coarse t u R x y) (sp:Space t u x) (ar:Arena t u R x)
    (floor:control t u.n+17≤R) (b:PortClip.Live t u s x) : PortClip.Live t u s y:=by
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have k:=before t u
  have q:=(PortRoster.regions t u).terminal
  apply StencilPivotWindow.keep b
  · intro i hi
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<StencilPivotCursor.key
      (StencilStartup.directory t u.n) (64*u.n)) ∨ x.index (header t+1)≤i at hi
    rcases hi with h|h|h|h
    · exact f.low sp ar _ (by omega) (by omega)
    · exact f.low sp ar _ (by omega) (by omega)
    · exact f.low sp ar _ (by omega) (by omega)
    have a:=under ar pos
    unfold PortGauge.Trim.Yard.endBox PortGauge.Trim.Yard.roof at a
    rw [PortGauge.Trim.Yard.pulseEq] at a
    have cost:=facts pos
    have n:64≤physical u.n:=by unfold physical;omega
    have m:=ar.above
    exact f.same _ (by omega) (by omega) (by omega) (.inr (by unfold PortStrips.output;omega))
      (.inr (by unfold stripe vault;omega))
  intro i _
  exact congrFun f.field _

#print axioms Coarse.buffer
end PortEpoch.Later.Chill
