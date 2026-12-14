import PortStripsPlace
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)
variable {orig : Ctrl F P} {boot : PortRosterBootPC.Ready t price D orig}
open PortAtlas (Panel Actual Evidence)
open PortScanRecovered (start)
open PortPivot (normalized)
open SinglePortStart (ordinary units)
open ParityBud (ends)

open PortOrder (Emit spare Turn Fixed guardAt avoidAt firstReg secondReg side tag inRange exactRange
  headEq weakOrder tailList)
open PortController (span)
open ParityPriceDigits (count)
variable {row : Bool} {reg : Nat} {data : List Nat}


theorem Node.testRoots (h : Node t D R d S s x r A rs E c i j)
    (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (roots t) x y (rootsFee D.u.n) ∧
      Node t D R d S s y r A rs E c i j ∧
      (PortChart.test y (.le 18 11) ↔ c.desk.ancestorAt i≠c.desk.ancestorAt j) := by
  let tag := h.ready.state
  obtain ⟨y,r,b⟩ := tag.circuit.testRoots h.win h.hit
  let fr := b.frame
  have geo := tag.shape.panel.geo wide
  have board := tag.shape.board.copy (y:=y) (fun i l u=>fr.same i
    (by unfold base at l;omega) (by unfold PortArm.limit mark;unfold output at u;omega))
  have roles : Words D.u.n R y c.desk := by
    intro l a
    rw [fr.same _ (by unfold bank;omega) (by unfold bank mark;omega)]
    exact tag.shape.panel.words l a
  have prices : Prices t D.u y c.desk := by
    intro l a
    rw [key,fr.val]
    exact tag.shape.panel.prices l a
  refine ⟨y,r,⟨⟨⟨b.circuit,⟨initial b.circuit roles prices,board,tag.shape.dir⟩,
    PortShadow.SignedAt.copy tag.signed fr.val⟩,h.ready.clear,h.ready.owns,h.ready.invoice⟩,
    h.hit,b.pair,h.moment⟩,?_⟩
  rw [PortChart.test,b.flag,b.cursor.zero]
  change (if c.desk.ancestorAt i=c.desk.ancestorAt j then 1 else 0 : Nat)≤0 ↔ _
  by_cases eq : c.desk.ancestorAt i=c.desk.ancestorAt j <;> simp [eq]


def orientTray (t : Table) := PortShadow.atlas t ;;ₚ layTray

theorem place (h : PortAtlas.Finale t D orig (PortZeroBill.log boot) c x i j)
    (proof : Evidence D (PortZeroBill.log boot) c) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (orientTray t) x y (1473*D.N+380) ∧
      Node t D (orig.index 2) D.d (labels D) (start D) y (roster D)
      (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) c i j ∧
      Good c.ledger (c.now D) := by
  let p := h.atHit.toPanel
  obtain ⟨z,r,fr,v,g,s,m,d,e⟩ := PortShadow.fromPanel p wide
  obtain ⟨y,k,quiet,b⟩ := layTrayRun m g wide p.order d e
  obtain ⟨invoice,claims,good⟩ := freshInvoice v.linked proof
  have u := quiet.circuit wide v
  have panel := quiet.panel wide v g.words g.prices
  exact ⟨y,(r.seq k).mono (by omega),⟨⟨⟨u,⟨panel,b,p.oriented⟩,s.copy quiet.val⟩,
    p.clear,claims,invoice⟩,h.pair,(quiet.pair (g.geo wide).2.2.2).trans (fr.pair.trans h.atHit.raw),
    proof.moment⟩,good⟩

def lead (t : Table) := PortAtlas.drive t ;;ₚ orientTray t ;;ₚ roots t
def leadFee (t : Table) (D : Job F P) (prev cur : PortPrefix.Book F P) :=
  PortAtlas.charge t D prev cur + (1473*D.N+380+rootsFee D.u.n)

theorem leadRun (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i' j', Runs D.sc D.u (lead t) x y (leadFee t D (PortZeroBill.log boot) b.ledger) ∧
      Reach t D (orig.index 2) D.d (labels D) (start D) y (roster D)
      (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b (PortZeroBill.log boot) i' j' ∧
      Good b.ledger (b.now D) := by
  obtain ⟨v,b,l,m,e,n,f⟩ := PortAtlas.evidenceFirst wide h
  obtain ⟨z,u,pre,g⟩ := place n f wide
  obtain ⟨y,k,r,test⟩ := pre.testRoots wide
  exact ⟨y,b,l,m,e.seq (u.seq k),⟨r,test,n.valid,n.grows,n.size,n.whole,f.edits,f.reads⟩,g⟩

#print axioms place
#print axioms leadRun
end PortStrips
