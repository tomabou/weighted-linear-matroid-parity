import PortChartRecutOrdinary
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRole (CutSafe recut locateBothRun SetUp sweepRun clippedBound)
open PortArm (address addressRun room)

open PortDeep (Sprouted sprout)
open PortShadow (Signed)
open PortRefresh (Prices Freshened installPrices Plan)
open PortLaunch.Records (ptr)
open PortOwnerView (reshape)
open PortScanArena (location)

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace paired)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit (latch Turnstile)
variable {f:Frontline F P} {U:Units f.desk.s.g Nat} {V:PortPrefix.Book F P}

open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard.Files (rootCell)
open PortSeat (Locator table)
open PortGrowth (Trail fixed place)
variable {cur:Nat}

open PortEpoch.Later (Resources Awake)
open BoardCalendar (Sample Log)
open PortLedger (Record)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {L:Log F P}

abbrev Earlier (t:Table) (u:Input F P) (x y:Ctrl F P): Prop:=
  ∀i,archive t u.n≤i → i<extent t u → (i<queueBase t u ∨ positions t u≤i) →
    y.index i=x.index i

theorem Bundle.chromePrefix (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (p:Primed t u R x s rr a d ds c k xs) (old:Mirrors t u R x a w)
    (bound:∀i∈a.shelf.axes,i<physical u.n) (small:2*k+1<physical u.n)
    (gate:a.s.mouth c∈a.shelf.axes)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (scope:∀l∈w.cs,∀i,w.sets l i=true→i∈a.shelf.axes)
    (wide:128≤header t) (reg:x.index (R+298*physical u.n)=vault u.n R) :
    ∃y,Runs sc u (pigment t) x y (pigmentFee u.n) ∧ Carved t u R x y k ∧
      Earlier t u x y ∧
      Fitted t u R y s rr a d ds c k xs ∧
      Mirrors t u R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  obtain ⟨z,e,h,v⟩:=p.matrixRun sc
  have hold:=old.read h.val
  have loc:=(PortArm.room p.base.arena).2.2.1
  have endQ:positions t u=queueBase t u+2*physical u.n:=rfl
  have lo:=(PortArm.room p.base.arena).2.1
  have high:=PortDeep.over (n:=u.n) (by have:=p.base.space.legal;omega) R
  have room:=(PortRole.space p.base.arena wide).2.1
  have regZ:=(h.keep (R+298*physical u.n) (by omega) (by omega)
    (by unfold PortArm.limit mark;omega)).trans reg
  have f:=v.gate.trans o.mouth
  have smallM:d.s.mouth c<physical u.n:=by rw [o.mouth];exact bound _ gate
  obtain ⟨g,run,step,_⟩:=sproutGiven sc v.base v.gate v.mask v.shipment.dir
    v.shipment.tags v.shipment.cargo smallM small wide regZ
  have vg:=v.low step.keep step.field step.res
  have pay:=hold.sprouted step room high bound
  obtain ⟨sg,dg⟩:=o.postSprout step hold.deep hold.signed scope hold.prices gate fresh bound small room
  have ne:=Shelf.freed fresh gate
  obtain ⟨y,run₂,step₂⟩:=PortRefresh.installRun sc vg.base.space vg.base.stored
    ((step.keep _ (by decide)).trans f) (bound _ gate) small ne.1 ne.2
  have frame:=(Carved.window h p.base.arena small).next step.keep
    (fun i clear=>step.val i clear.2.1 clear.2.2) step.res
  refine ⟨y,(e.seq run).seq run₂,frame.next step₂.keep (fun i clear=>step₂.vals i clear.1) step₂.res,
    ?_,vg.low step₂.keep step₂.field step₂.res,chromed sg dg pay step₂ room high small gate fresh⟩
  intro l low end₀ out
  have := PortFreshBank.before t u
  rw [step₂.keep l (by omega),step.keep l (by omega)]
  exact ((Rated.apply h).pre p.base.arena).early _ low end₀ out


theorem Bundle.coverPrefix (o:Bundle f.desk d f.mark ds U i j c)
    (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P)
    (p:Primed A.tab u R x s rr f.desk d ds c k xs)
    (old:Mirrors A.tab u R x f.desk w)
    (shown:Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols)
    (ps:f.desk.shelf.Sparse) (links:f.desk.s.Links f.desk.shelf.M)
    (bound:∀i∈f.desk.shelf.axes,i<physical u.n) (small:2*k+1<physical u.n)
    (gate:f.desk.s.mouth c∈f.desk.shelf.axes)
    (fresh:f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1)))
    (scope:∀l∈w.cs,∀i,w.sets l i=true→i∈f.desk.shelf.axes)
    (wide:128≤header A.tab) (reg:x.index (R+298*physical u.n)=vault u.n R)
    (before:Stamp u f V s (k::xs)) (nd:(k::xs).Nodup) (pol:f.desk.s.Plan c (2*k) (2*k+1)) :
    ∃y s₁ s₂ r q,Runs sc u (press A) x y
      (pressFee A u.n (observed d ds c (physical u.n)).length r q) ∧
      Covered A.tab u R f d ds w c k x y s s₁ s₂ rr xs r q V ∧ Earlier A.tab u x y := by
  obtain ⟨z,e,frame,early,h,m⟩:=o.chromePrefix sc p old bound small gate fresh scope wide reg
  obtain ⟨y,s₁,s₂,r,q,step,iss⟩:=o.installRun A sc h.base shown ps links bound fresh small
    h.parent h.gate h.mask before.real.1 before.zero nd pol (paired before.present before.real.2) h.shipment
  exact ⟨y,s₁,s₂,r,q,e.seq step,⟨frame.close iss.guard iss.pre.val iss.pre.res,⟨z,iss⟩,
    fun i b=>(iss.bits i b).trans (h.mask i b),
    iss.plan ps fresh bound small h.words m.prices h.base.arena,m.read iss.pre.val,
    iss.stamp o bound fresh pol before⟩,fun i l u out=>(iss.pre.early i l u out).trans (early i l u out)⟩


theorem Bundle.routineRunPrefix (o:Bundle f.desk d f.mark ds U i j c)
    (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P) (hot:Bool)
    (h:Inputs A.tab u R f d ds w c k x s rr xs cur V)
    (wide:128≤header A.tab) (win:(x.index (fromReg hot),x.index (toReg hot))=(i,j)) :
    ∃y s₁ s₂ r q,Runs sc u (routine A hot) x y
      (routineFee A u.n (observed d ds c (physical u.n)).length r q) ∧
      Printed A.tab u R f d ds w c k x y s s₁ s₂ rr xs r q V ∧ Earlier A.tab u x y := by
  have high:=(place R h.small).lower
  obtain ⟨x₁,r₁,q₁,m₁⟩:=o.primeRun sc hot h.base wide win h.dir h.tags h.bound
      h.small h.colors h.words h.reg.base high
  have reg:=q₁.reg h.base.arena h.reg
  have loc:=q₁.loc h.base.arena high h.loc
  obtain ⟨r,st⟩:=h.stem
  obtain ⟨x₂,r₂,m₂,t₂,ar⟩:=o.sprig sc m₁ reg loc wide h.ps h.small h.shown
    h.bound (o.before.trans st) h.fresh
  have lo:=(PortRole.space h.base.arena wide).1
  have root:x₂.index (R+298*physical u.n)=vault u.n R:=
    (t₂.bank h.small _ (by have:=h.small;unfold fixed;omega) (by have:=h.small;omega)).trans reg.base
  have old:Mirrors A.tab u R x₂ f.desk w:=h.mirrors.read (t₂.val.trans q₁.val)
  obtain ⟨y,s₁,s₂,j,q,r₃,b,early⟩:=o.coverPrefix A sc m₂ old h.shown h.ps h.links h.bound
      h.small h.gate h.fresh h.scope wide root h.before h.nd h.pol
  refine ⟨y,s₁,s₂,j,q,(r₁.seq r₂).seq r₃,⟨x₁,x₂,q₁,t₂,ar,b⟩,?_⟩
  have pre:=Prefix.mask ((t₂.protected h.small rfl wide).mask m₁.base.arena) t₂.val
  intro l i h₀ out
  exact (early _ i h₀ out).trans ((pre.early _ i h₀ out).trans
    ((q₁.pre h.base.arena).early _ i h₀ out))


theorem ordinaryPrefix (A:Recipe .rect (2*K) (4*K+1)) (g:Awake A.tab sc u V x)
    (stock:Resources g E label pts L (k::xs))
    (deep:PortDeep.Exact u.n g.R x g.X.line.desk g.X.book)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (wide:128≤header A.tab) (win:(x.index 106,x.index 107)=(i,j)) :
    ∃y s₁ s₂ r q,Runs sc u (routine A false) x y
      (routineFee A u.n (observed g.d g.ds (g.X.line.desk.indexedFork i j) (physical u.n)).length r q) ∧
      Printed A.tab u g.R g.X.line g.d g.ds g.X.book (g.X.line.desk.indexedFork i j) k
        x y g.s s₁ s₂ g.r xs r q V ∧ Earlier A.tab u x y := by
  obtain ⟨o,p⟩:=ordinary g stock deep hit same
  exact o.routineRunPrefix A sc false p wide win

#print axioms Bundle.chromePrefix
#print axioms Bundle.coverPrefix
#print axioms Bundle.routineRunPrefix
#print axioms ordinaryPrefix
end PortEpoch.Physical.Recut
