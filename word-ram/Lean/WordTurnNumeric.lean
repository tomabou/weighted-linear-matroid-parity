import WordClockHeadroom
import WordWakeAccount
import WordPhaseLog
import WordTurnAccount
import WordTurnRelay




namespace WordAudit.Clock.Agenda.Send.High
open Lean.Grind WordRAM WordRAM.Native WordRAM.FieldCPU
open ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor 
open WordOrbit WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveIndexCost (depth)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open Fine (missFee)
open RollKernel (Recipe)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (wordCap wordPower constant)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k n R C D t : Nat} {u:ParityCode.Input F P} {sc:Scalars P} {x y:Sheet F P} {g:Bill}
  {ls:List (Invoice F P)} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {L G:PortLedger.Record}
  {a:Recipe .rect (2*k) (4*k+1)} {v:Ready sc u x}

/-- Exact integral ceiling for the complexity statement. The program does not
evaluate roots or this ghost budget. -/
def upper (C k n:Nat):=Nat.findGreatest (fun t=>t^(2*k)≤C^(2*k)*n^(5*k+1)) (C*n^3)

theorem upper_le (C k n:Nat):upper C k n≤C*n^3:=Nat.findGreatest_le _

theorem upper_power (hk:0<k) (C n:Nat):
    (upper C k n)^(2*k)≤C^(2*k)*n^(5*k+1):=by
  have z:0^(2*k)≤C^(2*k)*n^(5*k+1):=by simp [show 2*k≠0 by omega]
  exact Nat.findGreatest_spec (m:=0) (P:=fun t=>t^(2*k)≤C^(2*k)*n^(5*k+1))
    (Nat.zero_le _) z

theorem upper_of (hk:0<k) (hn:0<n) (h:t^(2*k)≤C^(2*k)*n^(5*k+1)):
    t≤upper C k n:=by
  apply Nat.le_findGreatest (P:=fun t=>t^(2*k)≤C^(2*k)*n^(5*k+1)) _ h
  apply (Nat.pow_le_pow_iff_left (show 2*k≠0 by omega)).mp
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))

theorem plus_power {x y:Nat} (a:x^(2*k)≤C^(2*k)*n^(5*k+1))
    (b:y^(2*k)≤D^(2*k)*n^(5*k+1)):
    (x+y)^(2*k)≤(2*max C D)^(2*k)*n^(5*k+1):=by
  have z:(max x y)^(2*k)≤(max C D)^(2*k)*n^(5*k+1):=by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right _ _) _))
    rw [max_eq_left h]
    exact a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_left _ _) _))
  apply Nat.le_trans (Nat.pow_le_pow_left (show x+y≤2*max x y by omega) _)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ z

def units (n:Nat):=n*n*width n*logUnit n

theorem unitsPower (hk:0<k) (hn:0<n) (C:Nat):
    (C*units n)^(2*k)≤(WordTime.coefficient C 1 k)^(2*k)*n^(5*k+1):=by
  have p:=FiveBound.rounded hn
  rw [Nat.pow_two] at p
  simpa using WordTime.envelope (C:=C) (d:=1) (m:=1) (t:=C*units n) hk hn p
    (by unfold units; simp only [Nat.mul_one,Nat.pow_one,Nat.mul_assoc];omega)

theorem growth (legal:u.Legal):
    highWidth u≤2*width u.n ∧
    (6*grand u).log2+2≤9*logUnit u.n ∧
    (2*physical u.n).log2≤8*logUnit u.n:=by
  have g:=WordPhaseLog.grand_ge legal
  have p:1≤u.n:=Nat.le_trans legal.1 legal.2.1
  have w:=FiveBound.width_cover u.n
  rw [Nat.pow_two] at w
  have sq:2*width u.n*(2*width u.n)=4*(width u.n*width u.n):=by ring
  have sl:(grand u).sqrt<2*width u.n:=Nat.sqrt_lt.mpr (by rw [sq];omega)
  have l:1≤logUnit u.n:=by unfold logUnit;omega
  have n0:u.n<2^(logUnit u.n):=by
    have h:u.n+2<2^(logUnit u.n):=(Nat.log2_lt (by omega)).mp (by unfold logUnit;omega)
    omega
  have h:2*physical u.n<2^(logUnit u.n+7):=by
    rw [Nat.pow_add]
    unfold physical
    change 2*(64*u.n)<2^logUnit u.n*128
    omega
  have b:=(Nat.log2_lt (show 2*physical u.n≠0 by unfold physical;omega)).mpr h
  have r:=(WordAudit.sizes legal).1
  have h₁:6*grand u<2^(logUnit u.n+5):=by
    rw [Nat.pow_add]
    change _<2^logUnit u.n*32
    omega
  have b₁:=(Nat.log2_lt (show 6*grand u≠0 by omega)).mpr h₁
  unfold highWidth blockWidth
  omega

theorem scale (legal:u.Legal):
    let G:=grand u
    G*(G*(((grand u).sqrt+1)*((6*grand u).log2+2)))≤72*units u.n ∧
    G*G*highWidth u*(depth (6*G)+1)≤72*units u.n:=by
  intro G
  have h:=WordPhaseLog.grand_ge legal
  have d:=WordPhaseLog.depth_log legal
  have ⟨w,l,_⟩:=growth legal
  have v:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) w)
    (show max ((6*grand u).log2+2) (depth (6*grand u)+1)≤9*logUnit u.n by omega)
  have f:(2*u.n)*(2*u.n)*(2*width u.n)*(9*logUnit u.n)=72*units u.n:=by unfold units;ring
  rw [f] at v
  constructor
  · change G*(G*(highWidth u*((6*G).log2+2)))≤_
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans v
  exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans v
#print axioms scale
#print axioms upper_power
end WordAudit.Clock.Agenda.Send.High






namespace WordAudit.Clock.Agenda.Send.High
open Lean.Grind WordRAM WordRAM.Native WordRAM.FieldCPU
open ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor 
open WordOrbit WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveIndexCost (depth)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open Fine (missFee)
open RollKernel (Recipe)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (wordCap wordPower constant)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k n R C D t : Nat} {u:ParityCode.Input F P} {sc:Scalars P} {x y:Sheet F P} {g:Bill}
  {ls:List (Invoice F P)} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {L G:PortLedger.Record}
  {a:Recipe .rect (2*k) (4*k+1)} {v:Ready sc u x}

open WordRAM.Native.Consult.Track.Flow (turnBase)

def ticket (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):=
  1000000000+256*StencilShearLoop.factor a.tab+A

def tax (a:Recipe .rect (2*k) (4*k+1)) (n A:Nat) (_:Invoice F P):=
  ticket a A*(n*width n*logUnit n)

def reserveAt (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P):=
  let N:=physical u.n
  (76*N+10)+N*StencilShearOne.fee a.tab (width u.n)+
    Bind.headroom a u (highRows u) (highWidth u)

def serviceAt (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P):=
  Bind.service a u (highRows u) (highWidth u)

def bankAt (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P):=
  clockBank a u (missFee u (highRows u) (highWidth u))

theorem replenish (a:Recipe .rect (2*k) (4*k+1))
    (paid:Debit v L y G g) (tr:Tracked u x L):
    bankAt a u y≤bankAt a u x+serviceAt a u:=Bind.noService a paid tr _ _

theorem taxCovered (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (A:Nat) (r:Invoice F P):
    let N:=physical u.n
    let w:=width u.n
    let rate:=12000+195*(2*N).log2+2*(StencilShearLoop.factor a.tab*w)
    turnBase u.n+1+(316+N*(76+rate))+420+10≤tax a u.n A r ∧
      1+(76*N+10)+N*StencilShearOne.fee a.tab w≤ticket a A*(u.n*w*logUnit u.n):=by
  dsimp only
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have w:=FiveBound.width_pos hn
  have l:0<logUnit u.n:=by unfold logUnit;omega
  have g:=StencilShearLoop.charged a.tab 1 w
  unfold StencilShearLoop.count StencilShearLoop.fee StencilShearOne.bodyFee at g
  rw [Nat.one_mul,Nat.succ_mul 1 (StencilShearLoop.factor a.tab*width u.n),Nat.one_mul] at g
  have f:=Nat.le_mul_of_pos_right (StencilShearLoop.factor a.tab*width u.n) l
  have b:=Nat.le_mul_of_pos_left (logUnit u.n) w
  have z:=(growth legal).2.2
  let c:=StencilShearLoop.factor a.tab
  have q:600000+76+(12000+195*(2*physical u.n).log2+2*(c*width u.n))+
      StencilShearOne.fee a.tab (width u.n)≤(1000000+4*c)*(width u.n*logUnit u.n):=by
    dsimp only [c]
    rw [Nat.add_mul, Nat.mul_assoc 4,←Nat.mul_assoc (StencilShearLoop.factor a.tab) (width u.n) (logUnit _)]
    omega
  have s:=Nat.mul_le_mul_left (physical u.n) q
  have t:physical u.n*((1000000+4*c)*(width u.n*logUnit u.n))≤ticket a A*(u.n*width u.n*logUnit u.n):=by
    rw [show physical u.n*((1000000+4*c)*(width u.n*logUnit u.n))=
      (64000000+256*c)*(u.n*width u.n*logUnit u.n) by unfold physical;ring]
    exact Nat.mul_le_mul_right _ (by unfold ticket c;omega)
  have d:=s.trans t
  rw [Nat.mul_add,Nat.mul_add (physical _), Nat.mul_comm _ (600000+76)] at d
  have eq:physical u.n*(76+(12000+195*(2*physical u.n).log2+2*(StencilShearLoop.factor a.tab*width u.n)))=76*physical u.n+physical u.n*(12000+195*(2*physical u.n).log2+2*(StencilShearLoop.factor a.tab*width u.n)):=by ring
  unfold c at d
  unfold turnBase tax
  have e:64≤physical u.n:=by unfold physical;omega
  constructor <;>omega

theorem taxFull (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (A:Nat):
    (ls.map (tax a u.n A)).sum≤(64*ticket a A)*units u.n:=by
  have h:ls.length≤64*u.n:=by have:=ph.bound.1;have:=WordPhaseLog.grand_ge legal;omega
  have eq:(ls.map (tax a u.n A)).sum=ls.length*(ticket a A*(u.n*width u.n*logUnit u.n)):=by
    clear ph h
    induction ls with
    | nil=>simp
    | cons v vs ih=>rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,tax,Nat.add_comm]
  rw [eq]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.le_of_eq (by unfold units;ring))

theorem earned (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (hk:0<k):
    ls.length*serviceAt a u+bankAt a u c.x≤
      (900000000*72)*units u.n+upper (110*coeff a) k u.n:=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  obtain ⟨D,E,bs,ts,tr,_⟩:=ph.trace
  have h:=clockCovered (a:=a) (tax:=missFee u (highRows u) (highWidth u)) c.ok tr
  obtain ⟨p,q⟩:=Bind.phaseRate legal ph a
  rw [Nat.mul_comm, Nat.add_comm,Nat.mul_assoc]
  exact (Nat.add_le_add_right h _).trans (p.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (scale legal).2) (upper_of hk hn q)))

#print axioms earned
#print axioms taxCovered
end WordAudit.Clock.Agenda.Send.High





namespace WordAudit.Clock.Agenda.Send.High
open Lean.Grind WordRAM WordRAM.Native WordRAM.FieldCPU
open ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor 
open WordOrbit WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveIndexCost (depth)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open Fine (missFee)
open RollKernel (Recipe)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (wordCap wordPower constant)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k n R C D t : Nat} {u:ParityCode.Input F P} {sc:Scalars P} {x y:Sheet F P} {g:Bill}
  {ls:List (Invoice F P)} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {L G:PortLedger.Record}
  {a:Recipe .rect (2*k) (4*k+1)} {v:Ready sc u x}

/-- A wake, a full rear stamp and an arbitrary recipe-dependent extra allowance.
    The latter does not depend on any current price, bit or register. -/
theorem withSlack (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal) (A:Nat) (r:Invoice F P):
    let N:=physical u.n
    let w:=width u.n
    let rate:=12000+195*(2*N).log2+2*(StencilShearLoop.factor a.tab*w)
    WordRAM.Native.Consult.Track.Flow.turnBase u.n+1+(316+N*(76+rate))+420+10+
      A*(u.n*w*logUnit u.n)≤tax a u.n A r:=by
  dsimp only
  have cap:=(taxCovered a legal 0 r).1
  have e:tax a u.n A r=tax a u.n 0 r + A*(u.n*width u.n*logUnit u.n):=by
    unfold tax ticket
    have split (a t w:Nat):(a+t)*w=(a+0)*w+t*w:=by rw [Nat.add_zero,Nat.add_mul]
    exact split _ _ _
  rw [e]
  exact Nat.add_le_add_right cap _


open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitCap)
open WordRAM.Native (eventSlots)

def premium (a:Recipe .rect (2*k) (4*k+1)) (n A:Nat) (v:Invoice F P):=
  (tax a n A v + (A+1)*unitCap a n)*eventSlots v

theorem premiumFull (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (A:Nat):
    (ls.map (premium a u.n A)).sum≤
      (192*ticket a A)*units u.n+(192*(A+1))*wordCap a u.n:=by
  have h:WordRAM.Native.slots ls≤192*u.n:=by
    have:=ph.bound
    have sz:=(WordAudit.sizes legal).2.1
    unfold physical at sz
    unfold WordRAM.Native.slots
    omega
  have eq:(ls.map (premium a u.n A)).sum=
      (ticket a A*(u.n*width u.n*logUnit u.n)+(A+1)*unitCap a u.n)*WordRAM.Native.slots ls:=by
    clear ph h
    induction ls with
    | nil=>rfl
    | cons v vs ih=>
      rw [List.map_cons,List.sum_cons,ih,slots_cons,Nat.mul_add]
      rfl
  rw [eq]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by unfold units;ring)
  rw [show (A+1)*unitCap a u.n*(192*u.n)=(192*(A+1))*(u.n*unitCap a u.n) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

def extraWords (A:Nat):=4+192*(A+1)

def factorAt (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):=
  (Send.multiplier a+awakeFactor)*72+192*ticket a A+900000000*72

def time (a:Recipe .rect (2*k) (4*k+1)) (A n:Nat):=
  factorAt a A*units n + extraWords A*wordCap a n + upper (110*coeff a) k n

def timeConst (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):=
  2*max (2*max (WordTime.coefficient (factorAt a A) 1 k) (extraWords A*constant a)) (110*coeff a)

theorem timePower (a:Recipe .rect (2*k) (4*k+1)) (hk:0<k) (hn:0<n) (A:Nat):
    time a A n^(2*k)≤timeConst a A^(2*k)*n^(5*k+1):=by
  have g:(extraWords A*wordCap a n)^(2*k)≤(extraWords A*constant a)^(2*k)*n^(5*k+1):=by
    rw [Nat.mul_pow,Nat.mul_pow (extraWords A) (constant a),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (wordPower a hn)
  exact plus_power (plus_power (unitsPower hk hn _) g) (upper_power hk _ _)

theorem cubic (hk:0<k) (hn:0<n) (h:t^(2*k)≤C^(2*k)*n^(5*k+1)):
    t≤C*n^3:=(upper_of hk hn h).trans (upper_le _ _ _)

def reserveFactor (a:Recipe .rect (2*k) (4*k+1)):=
  WordTime.coefficient (ticket a 0 + 3*(900000000*72)) 1 k + 3*(116*coeff a)+32

theorem reserveBound (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (hk:0<k) (active:0<ls.length):
    reserveAt a u≤reserveFactor a*u.n^3:=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hp:1≤u.n^3:=Nat.pow_pos hn
  obtain ⟨r,_⟩:=List.exists_mem_of_length_pos active
  have s:=(taxCovered a legal 0 r).2
  have c: u.n*width u.n*logUnit u.n≤units u.n:=by
    unfold units
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn))
  have y:=s.trans (Nat.mul_le_mul_left _ c)
  have w:=Nat.mul_le_mul_left 900000000 (scale legal).2
  obtain ⟨p,q⟩:=Bind.roomRate legal ph active a
  have z:=cubic hk hn q
  have b:=cubic hk hn (unitsPower hk hn (ticket a 0 + 3*(900000000*72)))
  rw [Nat.add_mul] at b
  unfold reserveAt reserveFactor
  simp only [Nat.add_mul,Nat.mul_assoc 3]
  change Bind.headroom a u (highRows u) (highWidth u)≤
    3*(900000000*(grand u*grand u*highWidth u*(depth (6*grand u)+1))+Fine.allField a u ls)+32 at p
  omega

def spaceConst (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):=
  timeConst a A+64*(constant a+reserveFactor a)

def space (a:Recipe .rect (2*k) (4*k+1)) (A n:Nat):=spaceConst a A*n^4

theorem address (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (hk:0<k) (A:Nat):
    time a A u.n+32*grand u*wordCap a u.n+ls.length*reserveAt a u≤space a A u.n:=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have ht:=cubic hk hn (timePower a hk hn A)
  have hc:=cubic hk hn (wordPower a hn)
  have g:32*grand u≤64*u.n:=by have:=WordPhaseLog.grand_ge legal;omega
  have rv:ls.length*reserveAt a u≤64*u.n*(reserveFactor a*u.n^3):=by
    by_cases e:0<ls.length
    · exact Nat.mul_le_mul (ph.bound.1.trans g) (reserveBound a legal ph hk e)
    rw [show ls.length=0 by omega,Nat.zero_mul];omega
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (ht.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul g hc)) rv)
  exact Nat.le_of_eq (by unfold space spaceConst;ring)

theorem account (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (ph:Phase c ls) (hk:0<k) (A:Nat):
    let tax₀:=premium (F:=F) (P:=P) a u.n A
    invoice a u (contactAt c).x ls tax₀+ls.length*serviceAt a u+bankAt a u c.x≤time a A u.n ∧
    ceiling a u (contactAt c).x ls tax₀+ls.length*(reserveAt a u+serviceAt a u)+bankAt a u c.x≤
      space a A u.n:=by
  intro tax₀
  have le:=Send.totals a ph legal tax₀
  have f:=Nat.mul_le_mul_left (Send.multiplier a+awakeFactor) (scale legal).1
  have cap:=premiumFull a legal ph A
  have recp:=earned a legal ph hk
  have z:=address a legal ph hk A
  unfold fixedFees at le
  rw [← Nat.mul_assoc _ 72 (units u.n)] at f
  unfold time factorAt at z ⊢
  rw [Nat.add_mul,Nat.add_mul,extraWords,Nat.add_mul 4] at z
  rw [Nat.mul_add ls.length,Nat.add_mul,Nat.add_mul,extraWords,Nat.add_mul 4]
  unfold tax₀ at *
  constructor <;>omega

#print axioms timePower
#print axioms account
end WordAudit.Clock.Agenda.Send.High



namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open _root_.WordAudit.Clock.Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}


variable {A:Nat}

/-- The maximum operation count and the maximum increase in address range
    for a phase are separate, and neither depends on the old address bound. -/
theorem Fitted.counted
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K
      (premium recipe u.n A) baseHi (reserveAt recipe u) (serviceAt recipe u) (bankAt recipe u))
    (ph:Phase c ls) (state:Arrival C prog recipe.tab sc u pc K c.x s m n baseHi)
    (mem:m≤46*grand u+2) (hk:0<k)
    (room:Small b (n+space recipe A u.n)):
    ∃o j z,Run C (env C u weights) prog s o j ∧
      HandRelay C prog recipe.tab sc u meet K (contactAt c).x o z ∧
      j≤time recipe A u.n ∧ z≤n+space recipe A u.n:=by
  have legal:u.Legal:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pkt,_⟩:=state
    exact pkt.en.en.legal
  have ⟨t₀,s₀⟩:=account recipe legal ph hk A
  have addr:=Nat.add_le_add_left s₀ n
  rw [←Nat.add_assoc,←Nat.add_assoc] at addr
  obtain ⟨o,j,z,run,h,t,e⟩:=a.phaseRelay ph state mem (room.down addr)
  exact ⟨o,j,z,run,h,t.trans t₀,e.trans addr⟩

#print axioms Fitted.counted
end High
end WordAudit.Clock.Agenda.Send
