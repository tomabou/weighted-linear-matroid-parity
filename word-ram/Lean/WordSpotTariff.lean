import WordSpotSpread
import WordSpotRows
import WordClockRawServe
import WordThreadGenerate
import WordFieldTariff
import WordHighBilling
import WordClockPrimerWarm
import WordClockSchedule

/-! Count both live probe calls, not just the clock-miss case. The
charged calendar has one full active sort, two generated search trees
and two scans for every invoice and once more at final contact. -/
namespace WordRAM.Native.Spot.Tariff
open Ordinary Lean.Grind ParityCode ForestLine.Executable PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordAudit
open PortController (grand)
open PortBill (physical)
open WordAudit.Clock (united)
open WordAudit.Clock.Agenda (population feeAll priceAll registerFeeAll trimmedFee sortCharge tuneFee)
open WordAudit.Clock.Agenda.Shelf (height span)
open ParityGuard
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc:Scalars P} {u:Input F P} {k n N l m d r w:Nat}
  {c:Cursor sc u} {ls:List (Invoice F P)} {a:Sheet F P}
  {tab:RollKernel.Recipe .rect (2*k) (4*k+1)}

def mass (n:Nat):=n*(blockWidth n*(height n+1))

theorem roots (h:0<n):
    blockWidth n=n.sqrt+1 ∧ blockCount n=(n+blockWidth n-1)/blockWidth n ∧
    blockCount n+blockWidth n≤2*(n.sqrt+1) ∧ blockWidth n*blockWidth n≤4*n ∧
    6*n<span n ∧ span n≤12*n ∧ 1≤height n:=by
  obtain ⟨_,e,_,g⟩:=blockDims h
  obtain ⟨u,v,_⟩:=WordAudit.Clock.Agenda.Shelf.small n h
  exact ⟨rfl,rfl,by unfold blockWidth at *;omega,g,u,v,by unfold height;omega⟩

theorem localRows (h:0<n) (size:N≤128*n)
    (len:(WordClockMin.task a).xs.length≤6*n):
    feeAll a (blockCount n) (blockWidth n) (height n) N (population a).length≤40000*mass n:=by
  have lim:(united a).length≤6*n:=
    Nat.le_trans (show (united a).length≤(WordClockMin.task a).xs.length from List.length_filter_le _ _) len
  have lim':(population a).length≤6*n:=by rw [population,List.length_mergeSort];exact lim
  have s:2^height n≤12*n:=(roots h).2.2.2.2.2.1
  obtain ⟨l,r,_,_⟩:=blockDims h
  have unit:7+WordAudit.Clock.unit (blockCount n) (blockWidth n)≤3000*blockWidth n:=by
    unfold WordAudit.Clock.unit;omega
  have bound:=Nat.mul_le_mul (Nat.mul_le_mul s (Nat.le_succ (height n))) unit
  have small:n≤mass n:=Nat.le_mul_of_pos_right _ (Nat.mul_pos l (Nat.succ_pos _))
  have lim₂:2^height n*height n*(7+WordAudit.Clock.unit (blockCount n) (blockWidth n))≤36000*mass n:=by
    refine Nat.le_trans bound ?_
    unfold mass
    rw [show 12*n*(height n+1)*(3000*blockWidth n)=36000*(n*(blockWidth n*(height n+1))) by ring]
  unfold feeAll priceAll registerFeeAll trimmedFee sortCharge tuneFee
    WordRAM.FieldCPU.Repair.Reseat.Scatter.fee WordAudit.Clock.Gather.cost
  omega

theorem readUnit (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal):
    Consult.bump tab u ≤ 2*FieldCPU.scale tab*blockWidth (grand u):=by
  have ⟨pos,lo,hi⟩:=sizes legal
  unfold physical at lo hi
  have r:= (FieldCPU.units tab (m:=u.n) (by omega)).2.2.2
  have bound:FiveBound.width u.n≤2*blockWidth (grand u):=by
    apply FiveBound.width_iff.mpr
    have h:=Nat.lt_succ_sqrt (grand u)
    rw [Nat.pow_two,Nat.mul_mul_mul_comm]
    unfold blockWidth
    simp only [Nat.succ_eq_add_one] at h
    omega
  have t:=Nat.mul_le_mul_left (FieldCPU.scale tab) bound
  rw [←Nat.mul_assoc,Nat.mul_comm (FieldCPU.scale tab) 2] at t
  unfold Consult.bump;omega

def builder (d l:Nat):=19+Consult.Build.fee d l
def scan (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P) (a:Sheet F P)
    (role:Role):=
  (a.line.desk.domain role).length * Consult.Track.Live.rate tab u (height (grand u))
    (Spot.charge (blockCount (grand u)) (blockWidth (grand u))) + 8

theorem scanCap (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (len:(WordClockMin.task a).xs.length≤6*grand u) (role:Role):
    scan tab u a role≤(40000+12*FieldCPU.scale tab)*mass (grand u):=by
  have ⟨pos,_,_⟩:=sizes legal
  have q:(a.line.desk.domain role).length≤6*grand u:=
    Nat.le_trans (show (a.line.desk.domain role).length≤(WordClockMin.task a).xs.length
      from List.length_filter_le _ _) len
  have ⟨l,r,_,_⟩:=blockDims pos
  have bound:=readUnit tab legal
  let w:=blockWidth (grand u)
  let d:=height (grand u)
  have f:Spot.charge (blockCount (grand u)) w≤5900*w:=by unfold Spot.charge w;omega
  have cap:Consult.Track.Live.rate tab u d (Spot.charge (blockCount (grand u)) w)≤
      (6000+2*FieldCPU.scale tab)*(w*(d+1)):=by
    have a:=Nat.mul_le_mul_left d f
    have b:=Nat.le_mul_of_pos_right (2*FieldCPU.scale tab*w) (Nat.succ_pos d)
    rw [show d*(5900*w)=5900*(w*d) by ring] at a
    rw [Nat.add_mul,←Nat.mul_assoc (2*FieldCPU.scale tab)]
    unfold Consult.Track.Live.rate
    unfold w at *
    simp only [Nat.mul_add,Nat.mul_one] at b ⊢
    omega
  have t:=Nat.mul_le_mul q cap
  have g:1≤mass (grand u):=Nat.mul_pos pos (Nat.mul_pos l (Nat.succ_pos _))
  unfold scan
  unfold d w at t
  rw [show 6*grand u*((6000+2*FieldCPU.scale tab)*(w*(d+1)))=
    (36000+12*FieldCPU.scale tab)*mass (grand u) by unfold mass w d; ring] at t
  rw [Nat.add_mul] at t ⊢
  omega




def overhead (N:Nat):=
  WordAudit.Clock.Raw.price N + WordAudit.Clock.Agenda.Primer.expense N +
    (600*N+120)+(3+10*N)+100

def per (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P) (a:Sheet F P):=
  overhead (physical u.n)+
  feeAll a (blockCount (grand u)) (blockWidth (grand u)) (height (grand u))
    (physical u.n) (population a).length+
  2*builder (height (grand u)) (population a).length + scan tab u a .plus + scan tab u a .idle

theorem overheadBound (pos:0<n) (h:N≤128*n):overhead N≤400000*mass n:=by
  have le:n≤mass n:=Nat.le_mul_of_pos_right _ (Nat.mul_pos (blockDims pos).1 (Nat.succ_pos _))
  unfold overhead WordAudit.Clock.Raw.price WordAudit.Clock.Template.Census.cost
    WordAudit.Clock.Raw.time WordAudit.Clock.Raw.cost WordAudit.Clock.Agenda.Primer.expense
  omega

theorem treeBound (pos:0<n) (len:(WordClockMin.task a).xs.length≤6*n):
    builder (height n) (population a).length≤1000*mass n:=by
  have lim:(united a).length≤6*n:=
    Nat.le_trans (show (united a).length≤(WordClockMin.task a).xs.length from List.length_filter_le _ _) len
  have lim':(population a).length≤6*n:=by rw [population,List.length_mergeSort];exact lim
  have le:n*(height n+1)≤mass n:=Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left _ (blockDims pos).1)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n] at le
  have t:=Nat.mul_le_mul_left (height n) lim'
  rw [show height n*(6*n)=6*(height n*n) by ring] at t
  unfold builder Consult.Build.fee
  rw [Nat.mul_assoc 8]
  omega

def factor (tab:RollKernel.Recipe .rect (2*k) (4*k+1)):=600000+24*FieldCPU.scale tab

theorem perBound (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (len:(WordClockMin.task a).xs.length≤6*grand u):
    per tab u a≤factor tab*mass (grand u):=by
  obtain ⟨pos,_,size⟩:=sizes legal
  have h:=overheadBound pos size
  have q:=localRows pos size len
  have t:=treeBound pos len
  have l:=scanCap tab legal len .plus
  have r:=scanCap tab legal len .idle
  unfold factor per
  rw [Nat.add_mul,Nat.mul_assoc 24] 
  rw [Nat.add_mul,Nat.mul_assoc 12] at l r
  omega

open PortChart.Exit PortChart.Exit.Chronicle

def receipt (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P) (t:Sheet F P)
    (ls:List (Invoice F P)):= (ls.map (fun i=>per tab u i.tick.base)).sum + per tab u t

theorem allRows {D E:PortLedger.Record} {z:Sheet F P} {r:Ready sc u a}
    {bs:List Bill} {ts:List (WordAudit.Tick F P)}
    (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (chain:Chain r D z E bs ts ls) (track:Tracked u a D):
    receipt tab u z ls≤(ls.length+1)*(factor tab*mass (grand u)):=by
  induction chain with
  | @stop x a D _ _=>
    simpa [receipt] using perBound (a:=x) tab legal (WordClockMin.length a track).1
  | @cons x a D y z E G b bs r ts m ls δ step pay issued act fee price rest ih =>
    have bound:=perBound (a:=x) tab legal (WordClockMin.length a track).1
    have tail:=ih pay.next
    unfold receipt at tail ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,issued.whereAt]
    rw [Nat.succ_mul (ls.length+1)]
    omega

theorem phase (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (p:Phase c ls):
    receipt tab u (contactAt c).x ls ≤ 33*factor tab*
      (grand u*(grand u*(((grand u).sqrt+1)*((6*grand u).log2+2)))):=by
  obtain ⟨D,E,bs,ts,t,chain⟩:=p.trace
  have count:=p.bound.1
  have pos:=(sizes legal).1
  refine (allRows tab legal chain t).trans ((Nat.mul_le_mul_right _
    (show ls.length+1≤33*grand u by omega)).trans ?_)
  unfold mass blockWidth height
  exact le_of_eq (by ring)

#print axioms phase
end WordRAM.Native.Spot.Tariff
