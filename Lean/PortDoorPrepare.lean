import PortDoorPicks
import PortDoorPainted
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def stashOne (a:Nat) := block [.save 17 a,.inc 17]
theorem stashOneRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (a:Nat)
    (h:x.index 17=K) (high:49≤K):
    ∃y,Runs sc u (stashOne a) x y 2 ∧ y.index 17=K+1 ∧ y.index K=x.index a ∧
     (∀i,i≠17→i≠K→y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result:=by
  let b:=setI x K (x.index a)
  let y:=setI b 17 (K+1)
  have c:Runs sc u (stashOne a) x y 2:=by
    have q:=straight sc u x [.save 17 a,.inc 17]
    simp only [after,act,h] at q
    rw [set_ne _ _ (by omega:(17:Nat)≠K),h] at q
    exact q
  exact ⟨_,c,set_eq _ _ _,(set_ne _ _ (by omega)).trans (set_eq _ _ _),
    fun _ l m=>(set_ne _ _ l).trans (set_ne _ _ m),rfl,rfl,rfl⟩

def stash := (((offset 17 37 1 6 ;;ₚ stashOne 32) ;;ₚ stashOne 33) ;;ₚ stashOne 34) ;;ₚ stashOne 42
structure Stored (x:Ctrl F P) (L r i j T:Nat) : Prop where
  parent:x.index L=r
  gate:x.index (L+1)=i
  tip:x.index (L+2)=j
  root:x.index (L+3)=T

theorem stashRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (a:x.index 37=A)
    (low:49≤A) (n:x.index 1=N):
    ∃y,Runs sc u stash x y (9*N+11) ∧ Keep x y 10 17 (A+6*N) (A+6*N+4) ∧
      Stored y (A+6*N) (x.index 32) (x.index 33) (x.index 34) (x.index 42):=by
  obtain ⟨b,r,f,l⟩:=offsetRun sc u x 17 37 1 6 (by decide) (by decide) (by decide)
  rw [a,n,Nat.mul_comm N] at l
  rw [n] at r
  obtain ⟨d,s,m,p,e,v,h,g⟩:=stashOneRun sc u b 32 l (by omega)
  obtain ⟨d₁,s₁,m₁,p₁,e₁,v₁,h₁,g₁⟩:=stashOneRun sc u d 33 m (by omega)
  obtain ⟨d₂,s₂,m₂,p₂,e₂,v₂,h₂,g₂⟩:=stashOneRun sc u d₁ 34 m₁ (by omega)
  obtain ⟨y,s₃,_,p₃,e₃,v₃,h₃,g₃⟩:=stashOneRun sc u d₂ 42 m₂ (by omega)
  refine ⟨_,((((r.seq s).seq s₁).seq s₂).seq s₃).mono (by omega),⟨?_,
    h₃.trans (h₂.trans (h₁.trans (h.trans f.field))),v₃.trans (v₂.trans (v₁.trans (v.trans f.val))),
    g₃.trans (g₂.trans (g₁.trans (g.trans f.res)))⟩,⟨?_,?_,?_,?_⟩⟩
  · intro i a b
    rw [e₃ _ (by omega) (by omega),e₂ _ (by omega) (by omega),e₁ _ (by omega) (by omega),
      e _ (by omega) (by omega),f.same _ (by omega) (by omega)]
  · rw [e₃ _ (by omega) (by omega),e₂ _ (by omega) (by omega),e₁ _ (by omega) (by omega),
      p,f.same 32 (by decide) (by decide)]
  · rw [e₃ _ (by omega) (by omega),e₂ _ (by omega) (by omega),p₁,
      e _ (by omega) (by omega),f.same 33 (by decide) (by decide)]
  · rw [e₃ _ (by omega) (by omega),p₂,e₁ _ (by omega) (by omega),e _ (by omega) (by omega),
      f.same 34 (by decide) (by decide)]
  rw [p₃,e₂ _ (by omega) (by omega),e₁ _ (by omega) (by omega),e _ (by omega) (by omega),
    f.same 42 (by decide) (by decide)]

end PortDoorExec

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (Fade Soft fixed rodRun attachRun joinRun attach join)
open ParityMachine ParityRectRun PortChart
variable {M S U D A I G R E Z : Nat} {y z : Ctrl F P} {js : List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt slots masks)
open PortEpoch.Physical.Door (Tableau)
open PortEpoch.Physical.Reader.Bit (ownerRow)
open TensorBlocks (Table)
variable {tb:Table} {e₀:FiveStore.Store F} {rr:PortRoster.Roster}
  {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat} {ask:Nat→Bool}
local notation "grid" => Tableau tb u R x e₀ rr s w routes storage d ds f past δ k ask
local notation "V₀" => vault u.n R
local notation "P₀" => queueBase tb u
local notation "A₀" => (V₀+8*(N₀*N₀))
local notation "F₀" => (A₀+4*N₀)
local notation "G₀" => PortSeat.handle u.n R
local notation "U₁" => (V₀+8*N₀)
local notation "D₁" => PortShadow.base u.n R
local notation "kids" => w.cs.reverse.filter ask

open PortDoorExec (stash Raw Stored panelRun SliceFrame)
open PortScanArena (mark)
open StencilPort (header)
open PortBill (physical)
open PortGauge.Trim.Yard (vault)
local notation "B₀" => (A₀+6*N₀)
local notation "C₀" => (A₀+12*N₀)
local notation "r₀" => Station.father s.desk (D₀)
structure Front (x y:Ctrl F P) (A N:Nat) (q:Tiles) (r T₀:Nat) (b:ForestLine.Executable.Shelf F)
    (rs cs:List Nat):Prop where
  same:∀i,i<10∨37<i→i<A+4*N∨A+18*N≤i→y.index i=x.index i
  val:∀i,i<12∨13<i→y.value i=x.value i
  field:y.field=x.field
  res:y.result=x.result
  panel:Panel q b rs cs
  data:SliceFrame y (A+12*N) rs cs
  backup:PortDoorExec.Stored y (A+6*N) r q.g q.t T₀
  paint:Paint q N (fun i=>y.index (A+4*N+i))

def front := (grow ;;ₚ stash) ;;ₚ PortDoorExec.panel
def earlyFee (N d:Nat) := (findFee N d+(9*N+11))+(148*N+65)

theorem Paint.same {f g:Nat→Nat} (p:Paint q N f) (h:∀i,i<N→g i=f i):
    Paint q N g :=
  ⟨fun i m=>by rw [h _ m,p.port _ m],fun i m e=>by rw [h _ m] at e ⊢;exact p.pair _ m e⟩

include c
theorem Sites.frontRun (z:grid):
    ∃y,∃rs cs:List Nat,Runs sc u front x y (earlyFee (N₀) (kids).length) ∧
      Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R) s.desk.shelf rs cs:=by
  have e:=c.area z
  have raw:=e.raw
  have room:=e.room
  have n:=z.ready.bank.space.nonzero
  have live:=(slice a.toRoundInvariant c.mem c.pay).axis
  have bd:=boundGrid z
  have lim : (w.tip k)<N₀:=bd _ (live c.lay.tip)
  have sm : (Y)<N₀:=bd _ (live c.lay.gate)
  obtain ⟨v,p,m⟩:=c.growRun z
  have ma : v.index 37=A₀:=(m.same _ (by decide) (by omega)).trans z.work
  have mn : v.index 1=N₀:=(m.same _ (by decide) (by omega)).trans z.size
  obtain ⟨b,r,d₁,h⟩:=PortDoorExec.stashRun sc u v ma (by omega) mn
  rw [m.same 32 (by decide) (by omega),m.same 33 (by decide) (by omega),
    m.same 34 (by decide) (by omega),m.same 42 (by decide) (by omega),
    z.father,z.gate,z.tip,z.markAt] at h
  have raw₁:PortDoorExec.Raw b (A₀) (extent tb u) (N₀):=
    ⟨(d₁.same 1 (by decide) (by omega)).trans mn,
     (d₁.same 26 (by decide) (by omega)).trans m.partner,
     (d₁.same 37 (by decide) (by omega)).trans ma,
     (d₁.same 39 (by decide) (by omega)).trans ((m.same _ (by decide) (by omega)).trans z.extentAt)⟩
  have code:∀i,i<N₀→b.index (extent tb u+i)=(rr i).code:=by
    intro i mi
    rw [d₁.same _ (by omega) (by omega),m.same _ (by omega) (by omega)]
    exact z.ready.plan.encoded i mi
  obtain ⟨y₁,q₁,w₁,o⟩:=panelRun sc u raw₁ raw room
    ((d₁.same 34 (by decide) (by omega)).trans ((m.same _ (by decide) (by omega)).trans z.tip))
    ((d₁.same 33 (by decide) (by omega)).trans ((m.same _ (by decide) (by omega)).trans z.gate))
    lim sm code
  have pp:Paint (TQ) (N₀) (fun i=>b.index (F₀+i)):=
    m.paint.same (fun i mi=>d₁.same _ (by omega) (by omega))
  have show₀:=z.ready.plan.sides
  have clean:=z.ready.plan.clear
  rw [z.shelf] at show₀ clean
  have sub₀:(TQ).ports⊆s.desk.shelf.axes:=fun _ l=>live (Tiles.listed.mp l).1
  refine ⟨y₁,_,_,(p.seq r).seq q₁,?_,?_,w₁.field.trans (d₁.field.trans m.field),
    w₁.res.trans (d₁.res.trans m.res),?_,o,?_,pp.same (fun i mi=>w₁.same _ (by omega) (by omega))⟩
  · intro i a l
    rw [w₁.same _ (by omega) (by omega),d₁.same _ (by omega) (by omega),m.same _ (by omega) (by omega)]
  · exact fun i hi=>(congrFun (w₁.val.trans d₁.val) i).trans (m.val i hi)
  · exact pp.panel c.lay show₀ clean (fun _ l=>bd _ (sub₀ l)) sub₀
  exact ⟨(w₁.same _ (by omega) (by omega)).trans h.parent,
    (w₁.same _ (by omega) (by omega)).trans h.gate,
    (w₁.same _ (by omega) (by omega)).trans h.tip,
    (w₁.same _ (by omega) (by omega)).trans h.root⟩

open PortDoorExec (stashOneRun stashRun)

#print axioms stashOneRun
#print axioms stashRun
#print axioms Paint.same
#print axioms Sites.frontRun
end PortChart.Exit.Doorway
