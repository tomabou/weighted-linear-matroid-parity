import WordFieldReturnLaunch
import WordFieldBirthTariff
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

open Low32.Chrono (Index)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)

open Pay (Pool Current)
open Low32.Chrono.Tint.Photo (Taken)
open Centers (Archived Intact)

open Pay.Cycle (Fixed labelAtRow)

open Low32.Salary.Gather (desc)
open Pay.Cycle (groupBill groupCount pairCode Untouched)
open Reentry (Restarted)
open Centers (output Catalog phaseFee)
variable {c:Cursor sc u} {cold:Nat}

open Low32.Chrono
open WordAudit (blockCount blockWidth blockDims)

theorem metadata (fr:Frame H D) (sm:Small b 66) (o:Tint.Return.Output H.main N c):
    Tint.Return.Output D.main N c:=by
  have g:=fr.other 8 (sm.down (by decide)) (by decide)
  have g₂:=fr.other 2 (sm.down (by decide)) (by decide)
  have g₇:=fr.other 7 (sm.down (by decide)) (by decide)
  have g₅:=fr.other 5 (sm.down (by decide)) (by decide)
  have g₁₄:=fr.other 14 (sm.down (by decide)) (by decide)
  have g₁₅:=fr.other 15 (sm.down (by decide)) (by decide)
  have t:=fr.current sm o.current
  have y:=o.chart.copy (y:=D.main) (fun p lo hi=>fr.other p (sm.down (by omega)) (by omega))
  have a:Low32.Chrono.Record.Data D.main N (after c):=
    fun _ m _ l=>(g₁₅ _ _).trans (o.record _ m _ l)
  have flags:Tint.Return.Flags D.main N c:=
    ⟨⟨y,a⟩,t.active,t.pin,fun _ m=>⟨(g _ _).trans (o.rows _ m).inv,
      (g _ _).trans (o.rows _ m).fwd,(g _ _).trans (o.rows _ m).row⟩,
     fun _ m=>(g₂ _ _).trans (o.mask.first _ m),fun _ m=>(g₂ _ _).trans (o.mask.last _ m),
     fun _ m _ l=>(g₇ _ _).trans (o.mask.bits _ m _ l)⟩
  have p:Placed D.main (after c):=
    ⟨fun _ m=>(g₁₄ _ _).trans (o.seeded.left _ m),fun _ m=>(g₁₄ _ _).trans (o.seeded.right _ m),
     fun _ m=>(g₁₄ _ _).trans (o.seeded.keys _ m),(g₅ _ _).trans o.seeded.count⟩
  obtain ⟨f,d,e⟩:=o.model
  exact ⟨⟨flags,p,t.marks⟩,⟨f,fun i mi=>⟨(g _ _).trans (d i mi).1,
    (g _ _).trans (d i mi).2.1,(g _ _).trans (d i mi).2.2⟩,e⟩,t⟩

def returnCode (pc:Nat):=Tint.Return.program++beginCode (pc+25)
theorem returnLength (pc:Nat):(returnCode pc).length=164:=by
  rw [returnCode,List.length_append,beginCode_length];rfl

def returnCost (c:Cursor sc u) (r w price:Nat):=
  Tint.Return.cost c+startupCost c r w price

theorem returnAt (front tail:List Code) (pc:Small b (front.length+163))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Seeds.Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M) (chart:Reentry.Chart (after c) H.main (capacityN u.n+1))
    (record:Low32.Chrono.Record.Data H.main (capacityN u.n) (after c))
    (bank:Raw.LowBank sc (grand u) (after c).book buf):
    let z:=after c
    let dec:=desc w (grand u)
    let m:=beginAt c
    ∃D q V' M',Run C I (front++returnCode front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+164))) q ∧ q≤returnCost c r w price ∧
      ReadyFile D m ∧ TripleTable D V' M' m r w K ∧
      Ledger D sc u z V' M' dec m [] ∧
      Intact V M (Reentry.size c) V' M' ∧
      Archived D.main z (baseOf c) (capacityN u.n+1) ∧
      Fixed sc u z z buf V' M' dec m (baseOf c) D.main ∧
      Focused sc u z V' M' dec m (Reentry.origin c) ∧
      get D.main .gram 13 0 1=Reentry.origin c ∧
      Tint.Return.Output D.main (capacityN u.n) c ∧
      ∃Y:File b, Tint.Return.Clear H.main Y.main ∧ Frame Y D:=by
  obtain ⟨Y,q,a,f,t,_,keep,o⟩:=Tint.Return.launch (codec:=C) (I:=I) (σ:=σ) front
    (beginCode (front.length+25)++tail) (pc.down (by omega)) e.legal nreg room.cap s chart record
  let head:=front++Tint.Return.program
  have len:head.length=front.length+25:=by unfold head;rw [List.length_append];rfl
  obtain ⟨D,q',V',M',r₁,f₁,cfg,tab,l,g,fr,arc,fix,focus,pin,_⟩:=startup (C:=C) (I:=I) (σ:=σ)
    head tail (pc.down (by rw [len])) e busy input big nreg room t o.chart o.current o.model bank
  rw [len] at r₁
  simp only [returnCode,head,List.append_assoc] at a r₁ ⊢
  exact ⟨D,_,V',M',a.append r₁,Nat.add_le_add f f₁,cfg,tab,l,g,arc,fix,focus,pin,
    metadata fr s.env.constants.space o,Y,keep,fr⟩


theorem returnTariff (en:Enabled T sc u (after c)):
    returnCost c (blockCount (grand u)) (blockWidth (grand u)) (priceAt u) ≤
      210000000*phaseUnit u:=by
  let n:=grand u
  let w:=blockWidth n
  let N:=capacityN u.n
  let k:=Tint.Archive.count c
  let t:=Tint.Archive.size c
  have sm:=Tint.Return.sizes c
  have nle:N≤128*n:=(WordAudit.sizes en.legal).2.2
  have pos:1≤n:=(WordAudit.sizes en.legal).1
  have split:t=2*(n+k):=sm.split
  have lim:t≤6*n:=sm.bound
  have square:n≤n*n:=Nat.le_mul_of_pos_right n pos
  have width:1≤w:=(blockDims pos).1
  have billed:n*n≤phaseUnit u:=by
    change n*n≤n*(n*w)
    rw [←Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ width
  have batch:=Nat.mul_le_mul (show Tint.Locate.rate N k≤2300*n by unfold Tint.Locate.rate;omega) nle
  rw [show (2300*n)*(128*n)=294400*(n*n) by ring] at batch
  have table:=Nat.mul_le_mul (show k≤2*n by omega)
    (show 4+N*(1+2*7+1+(1+2*1+1+1)+41+1+3)+3≤9000*n by omega)
  rw [show 2*n*(9000*n)=18000*(n*n) by ring] at table
  have painted:=Nat.mul_le_mul nle (show Tint.Station.form.rate≤50000 by decide)
  have bound:Tint.Return.cost c≤10000000*phaseUnit u:=by
    change 35+76+(32+(8+N*30+t*30+(4+Tint.Locate.rate N k*N)+
      Low32.Ingest.cost 7 1 k N 41+(8+187*t))+(100+150*N+500*k)+(4+N*Tint.Station.form.rate))≤_
    unfold Low32.Ingest.cost
    omega
  unfold returnCost
  have:=startupTariff en
  omega

#print axioms returnAt
#print axioms returnTariff
end Rise
end Account
end Bias
end WordRAM.Native
