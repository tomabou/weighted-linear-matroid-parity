import WordAuditSparse
import WordAuditPhase
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 320000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open PortEpoch.Physical PortEpoch.Physical.Sparse
open WordOrbit (Contact)
variable {ts : List (Tick F P)}

theorem renewal (ready:Ready sc u x) (c:Contact x) :
    x.harvest.Renewal sc u x.routes x.pages := by
  obtain ⟨stop,i,j,meet⟩:=c
  have diff:x.line.desk.ancestorAt i≠x.line.desk.ancestorAt j:=by
    intro yes
    simp [Frontline.next,meet,yes] at stop
  unfold Sheet.harvest
  rw [meet]
  exact ready.state.cross meet diff

theorem terminal (ready:Ready sc u x) (track:Tracked u x D) (c:Contact x) :
    let h:=x.harvest
    (render sc u h).Perm h.walk ∧ (keys h).length≤h.walk.length ∧
    (reals sc u h).length≤h.walk.length ∧ (render sc u h).Nodup ∧
    h.walk.length≤6*grand u := by
  intro h
  have live:= (renewal ready c).restart
  have hit:h.Contact sc u:=live.contact
  obtain ⟨ok,k,r,nd⟩:=recovered hit live.busy ready.state.prior.main rfl
  have sub:h.walk⊆h.front.desk.shelf.axes:=by
    have cut := hit.phase.base.escrow.transaction hit.phase.base.armed.ready.live hit.cards.openEdges
      hit.cards.ports hit.collision hit.distinct
    intro i m
    rcases List.mem_append.mp (cut.listed.subset m) with l|r
    · exact List.mem_append_left _ (h.front.desk.shelf.rowSub h.walk l)
    exact List.mem_append_right _ (h.front.desk.shelf.colSub h.walk r)
  obtain ⟨_,act⟩:=track
  exact ⟨ok,k,r,nd,Nat.le_trans ((ok.nodup_iff.mp nd).length_le_of_subset sub)
    (ready.state.bounded act).2⟩

def Decoded (sc:Scalars P) (u:Input F P) (r:Tick F P) :=
  ∀k δ,r.key=some (k,δ)→
    let x:=r.base
    let s:=x.pre.line
    PageBits u x.book k (requestDoor s x.book x.pages k) (bitReal sc u s x.book k)

theorem decoded {r:Tick F P} (paid:Debit a D y E b) (issue:Issued u x b D E r) :
    Decoded sc u r := by
  intro k δ hit
  rcases issue.origin with ⟨rfl,_⟩|⟨k',δ',rfl,on,won,_⟩
  · contradiction
  have eq:(k',δ')=(k,δ):=Option.some.inj hit
  cases eq
  obtain ⟨mem,fall,_⟩:=Books.won won
  have closed:ParityGuard.Closed x.line.desk.s.g x.line.desk.shelf.M:=by
    cases paid.event with
    | release closed => exact closed
    | _ => contradiction
  exact doorBits (a.before closed).state.toRoundInvariant mem fall

theorem Trace.readouts (p:Trace a D y E bs ts) :
    ∀r∈ts,Decoded sc u r := by
  induction p with
  | done => simp
  | next _ paid issue _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact decoded paid issue
    exact ih _ hs

def reads (ts:List (Tick F P)) (y:Sheet F P) :=
  (ts.filterMap Tick.key).length+(keys y.harvest).length

theorem Trace.read_cost (p:Trace a D y E bs ts) (track:Tracked u x D) (busy:0<x.debt u) :
    reads ts y≤38*grand u ∧ (∀r∈ts,Decoded sc u r) ∧
    (render sc u y.harvest).Perm y.harvest.walk := by
  obtain ⟨last,st,_⟩:=p.driven.path.last track
  obtain ⟨ok,k,_,_,few⟩:=terminal last st p.contact
  refine ⟨?_,p.readouts,ok⟩
  have count:=(p.limits track busy).1
  have short:=List.length_filterMap_le Tick.key ts
  unfold reads
  omega


/-- Replace the hidden archive request by a price-derived bit read, not an
assumption that the entire archive and its hidden order are already in RAM. -/
theorem released_target {w:Books P} {k:Nat} {L M:List Nat}
    (ev:u.m%2=0) (bits:PageBits u w k L M) (j:Nat) :
    Slice.reals u w j (L.filter (w.sets j)) = Slice.reals u w j (M.filter (w.sets j)) := by
  unfold Slice.reals
  apply List.filter_congr
  intro i mi
  have small: i<2*grand u:=(raw_iff ev i).mp (decide_eq_true mi)
  simp only [List.mem_cons,List.mem_filter,bits.plain i,small,and_true]

def priceJob (sc:Scalars P) (u:Input F P) (r:Tick F P) (j:Nat) :=
  let x:=r.base
  let s:=x.pre.line
  let w:=x.book
  let (k,δ):=r.key.getD (0,0)
  let M:=bitReal sc u s w k
  let target:=Slice.reals u w j (M.filter (w.sets j))
  let gate:=s.desk.s.entry (w.stalk k)
  let W:=w.tick s.desk s.mark δ
  door (FiveIndexCost.depth (6*grand u)) j (w.tip j) gate W target x.routes x.line.desk.shelf.axes

def fromPrices (sc:Scalars P) (u:Input F P) (ts:List (Tick F P)) :=
  ts.flatMap fun r=>r.children.map (priceJob sc u r)


theorem priced (ev:u.m%2=0) (k:Nat) (δ:Lex P)
    (dec:Decoded sc u (due u x k δ)) (j:Nat) :
    priceJob sc u (due u x k δ) j=rowJob u (due u x k δ) j := by
  have target:=released_target ev (dec k δ rfl) j
  let s:=x.pre.line
  let w:=x.book
  let W:=w.tick s.desk s.mark δ
  let gate:=s.desk.s.entry (w.stalk k)
  exact congrArg (fun L=>door (FiveIndexCost.depth (6*grand u)) j (w.tip j)
     gate W L x.routes x.line.desk.shelf.axes) target.symm


theorem single {r:Tick F P} (paid:Debit a D y E b) (issue:Issued u x b D E r) :
    r.children.map (priceJob sc u r) = r.children.map (rowJob u r) := by
  have dec:=decoded paid issue
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_⟩
  · simp only [bare,List.map_nil]
  exact List.map_congr_left (fun j _=>priced a.state.even k δ dec j)
#print axioms single

theorem Trace.actual (p:Trace a D y E bs ts) :
    fromPrices sc u ts=doors u ts := by
  unfold fromPrices doors
  induction p with
  | done => simp only [List.flatMap_nil]
  | next _ paid issue _ ih =>
    simp only [List.flatMap_cons,single paid issue,ih]

#print axioms Trace.actual
#print axioms Trace.read_cost
end WordAudit
