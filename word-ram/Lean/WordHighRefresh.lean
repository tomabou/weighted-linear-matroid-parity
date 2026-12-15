import WordHighRun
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



namespace Bias.Pay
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


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}


variable {Q:Inv b} {work:Nat→Bool} {L:Nat}



variable {start slot:Nat} {h₁:Mem b} {Y:Target} {V₀:Store} {M₀:Nat→Int}

variable {base:Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
open Centers (Bank Archived Offset)

open WordBootWeightInit (litAt)
variable {begin_:Bool} {tag ctr:Nat→Nat}

def pairCode (init:Bool) (header pc:Nat):=native pc header (pairSel init) Centers.adjust
def rawCode (final:Bool) (header pc:Nat):=native pc header (choose final) payment
def freshCode (header pc:Nat):=rawCode false header pc++pairCode false header (pc+31)

theorem pairLen (init:Bool) (header pc:Nat):(pairCode init header pc).length=33:=by
  rw [pairCode,nativeSize];rfl
theorem rawLen (final:Bool) (header pc:Nat):(rawCode final header pc).length=31:=by
  rw [rawCode,nativeSize];rfl
theorem freshLen (header pc:Nat):(freshCode header pc).length=64:=by
  rw [freshCode,List.length_append,rawLen,pairLen]

def closeCount (a:Sheet F P) (N:Nat):=numberOf (jobs true a a) N
def groupCount (init:Bool) (initial old now:Sheet F P) (N:Nat):=numberOf (pairs init initial old now) N
def freshCount (initial old now:Sheet F P) (N:Nat):=
  numberOf (jobs false old now) N+groupCount false initial old now N

theorem closeLe (a:Sheet F P) (N:Nat):closeCount a N≤(axes a).length:=by
  exact (List.nodup_range.filter _).length_le_of_subset
    (fun _ m=>((terminal _ _ _).mp (List.mem_filter.mp m).2).1)

theorem firstLe (a:Sheet F P) (N:Nat):groupCount true a a a N≤(axes a).length:=by
  exact (List.nodup_range.filter _).length_le_of_subset
    (fun _ m=>(pairHit (List.mem_filter.mp m).2).1.1)

theorem paidLe (old now:Sheet F P) (N:Nat):
    numberOf (jobs false old now) N≤(Raw.changed old now).length:=by
  exact (List.nodup_range.filter _).length_le_of_subset
    (fun _ m=>((normal _ _ _).mp (List.mem_filter.mp m).2).1)

theorem groupedLe (initial old now:Sheet F P) (N:Nat):
    groupCount false initial old now N≤(Raw.changed old now).length:=by
  apply Nat.le_trans _ (paidLe old now N)
  apply (List.nodup_range.filter _).length_le_of_subset
  intro i h
  obtain ⟨mi,ok⟩:=List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨mi,(Bool.and_eq_true_iff.mp ok).1⟩

theorem freshLe (initial old now:Sheet F P) (N:Nat):
    freshCount initial old now N≤2*(Raw.changed old now).length:=by
  unfold freshCount
  have:=groupedLe initial old now N
  have:=paidLe old now N
  omega

def groupBill (init:Bool) (initial old now:Sheet F P) (N r w L:Nat):=
  5+tariff (pairs init initial old now) (pairSel init) N (pairRate r w L)
def rawBill (final:Bool) (old now:Sheet F P) (N r w L:Nat):=
  5+tariff (jobs final old now) (choose final) N (paidRate r w L)
def freshBill (initial old now:Sheet F P) (N r w L:Nat):=
  rawBill false old now N r w L+groupBill false initial old now N r w L

theorem groupRun (init:Bool) (past:Enabled T sc u initial) (en:Enabled T sc u now)
    (wt:WordSize.Axis.Integers sc u W) (fit:3*maxPrice u W≤K)
    (bank:Raw.LowBank sc (grand u) initial.book buf) (cover:WordRoll.Covers dec (grand u))
    (map:Current H.main N now) (photo:init=false→Taken H.main old N)
    (ar:Archived H.main initial base (N+1)) (pos:0<base)
    (pending:Pending sc u init initial old now buf V M dec m base H.main)
    (room:RoomFor b 3 1 K w 1 1) (sm:Small b L)
    (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (cap:Small b (N+1)) (space:Small b 66) (hit:atReg H.env .hit m)
    (bound:∀i∈axes now,i<N) (free:m+groupCount init initial old now N≤L)
    (front tail:List Code) (pc:Small b (front.length+32)):
    let n:=m+groupCount init initial old now N
    ∃D q V' M',Run C I (front++pairCode init header front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+33))) q ∧
      q≤groupBill init initial old now N r w L ∧
      TripleTable D V' M' n r w K ∧ Published D N n ∧
      Fixed sc u initial now buf V' M' dec n base D.main ∧
      Archived D.main initial base (N+1) ∧ Intact V M m V' M' ∧
      Untouched H.main D.main (pairs init initial old now) 3:=by
  have act:=paired (r:=r) C I σ init past en wt fit bank cover map photo ar pos pending.fixed pending.rawFee room sm
  obtain ⟨D,q,V',M',g,c,t,p,r⟩:=run tb len cap space hit act free front tail
    (pc.down (by change front.length+23+9≤_;omega))
  exact ⟨D,q,V',M',g,c,t,p,issued pending r space (cap.down (by omega)) bound,
    r.same.archive space ar (by decide),r.data,r.same⟩

theorem closeRun (en:Enabled T sc u a) (wt:WordSize.Axis.Integers sc u W) (fit:maxPrice u W≤K)
    (cover:WordRoll.Covers dec (grand u)) (s:Pool H sc u a a V M dec m N l A)
    (done:Fixed sc u initial a buf V M dec m base H.main)
    (bound:∀i∈axes a,i<N) (room:RoomFor b 2 1 K w 1 1) (sm:Small b L)
    (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (cap:Small b (N+1)) (space:Small b 66) (hit:atReg H.env .hit m)
    (free:m+closeCount a N≤L)
    (front tail:List Code) (pc:Small b (front.length+30)):
    let n:=m+closeCount a N
    ∃D q V' M',Run C I (front++rawCode true header front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+31))) q ∧
      q≤rawBill true a a N r w L ∧
      TripleTable D V' M' n r w K ∧ Published D N n ∧
      (∀i∈axes a,get D.main .gram 13 (i+1) 0=labelAtRow D.main 0 i ∧
        Label sc (Ground u) V' M' dec n (labelAtRow D.main 0 i) (a.book.p i)) ∧
      Intact V M m V' M' ∧ Untouched H.main D.main (jobs true a a) 0:=by
  have small:Small b N:=cap.down (by omega)
  have act:=paid (r:=r) C I σ (.close _) en en wt fit cover s small bound room sm
  obtain ⟨D,q,V',M',g,c,t,p,r⟩:=run tb len cap space hit act free front tail
    (pc.down (by change front.length+21+9≤_;omega))
  exact ⟨D,q,V',M',g,c,t,p,allRaw done r space small bound,r.data,r.same⟩


theorem freshRun (tr:Debit ok G post' E bill)
    (en:Enabled T sc u a) (new:Enabled T sc u post') (past:Enabled T sc u initial)
    (wt:WordSize.Axis.Integers sc u W) (fit:3*maxPrice u W≤K)
    (bank:Raw.LowBank sc (grand u) initial.book buf) (cover:WordRoll.Covers dec (grand u))
    (ar:Archived H.main initial base (N+1)) (pos:0<base)
    (s:Pool H sc u a post' V M dec m N l A)
    (done:Fixed sc u initial a buf V M dec m base H.main)
    (bound:∀i∈axes a,i<N) (nextBound:∀i∈axes post',i<N)
    (rm:RoomFor b 2 1 K w 1 1) (rp:RoomFor b 3 1 K w 1 1) (sm:Small b L)
    (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (cap:Small b (N+1)) (space:Small b 66) (hit:atReg H.env .hit m)
    (free:m+freshCount initial a post' N≤L)
    (front tail:List Code) (pc:Small b (front.length+63)):
    let n:=m+freshCount initial a post' N
    ∃D q V' M',Run C I (front++freshCode header front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+64))) q ∧
      q≤freshBill initial a post' N r w L ∧
      TripleTable D V' M' n r w K ∧ Published D N n ∧
      Fixed sc u initial post' buf V' M' dec n base D.main ∧
      Archived D.main initial base (N+1) ∧ Intact V M m V' M' ∧
      ∃h,Untouched H.main h (jobs false a post') 0 ∧ Untouched h D.main (pairs false initial a post') 3:=by
  have small:Small b N:=cap.down (by omega)
  have act:=paid (r:=r) C I σ (.next tr) en new wt (by omega) cover s small bound rm sm
  let f₁:=front++rawCode false header front.length
  have f₁l:f₁.length=front.length+31:=by unfold f₁;rw [List.length_append,rawLen]
  unfold freshCount at free
  obtain ⟨Y,q,V₁,M₁,g,c,t,p,res⟩:=run tb len cap space hit act (by omega) front
    (pairCode false header (front.length+31)++tail) (pc.down (by rw [sizePayment];omega))
  have prior:=pendingNext tr done res space small nextBound
  obtain ⟨D,z,V',M',s₁,c₁,t₁,p₁,f,kept,vs,msg⟩:=groupRun (C:=C) (I:=I) false past new
    wt fit bank cover (res.same.current space s.map) (fun _=>res.same.taken space s.photo)
    (res.same.archive space ar (by decide)) pos prior rp sm t len cap space p.dst nextBound
    (by omega) f₁ tail (pc.down (by omega))
  rw [f₁l] at s₁
  dsimp only
  rw [freshCount,←Nat.add_assoc]
  simp only [freshCode,f₁,rawCode,pairCode,List.append_assoc] at g s₁ ⊢
  exact ⟨D,_,V',M',g.append s₁,Nat.add_le_add c c₁,t₁,p₁,f,kept,
    res.data.trans res.more vs,_,res.same,msg⟩

#print axioms freshRun
#print axioms freshLe
#print axioms groupRun
#print axioms closeRun
end Cycle
end Bias.Pay
end WordRAM.Native
