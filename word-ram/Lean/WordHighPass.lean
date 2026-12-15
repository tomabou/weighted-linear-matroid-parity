import WordHighPrint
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

theorem Untouched.taken (f:Untouched h₀ h₁ work slot) (sm:Small b 66)
    (a:Taken h₀ old N):Taken h₁ old N:=by
  have g:=f.plane 28 (sm.down (by decide)) (by decide)
  exact ⟨⟨fun i m=>(g _ _).trans (a.plus _ m),fun i m=>(g _ _).trans (a.idle _ m),
    fun i m=>(g _ _).trans (a.mark _ m),fun i m _ u v=>(g _ _).trans (a.prev i m _ u v)⟩,
    fun i m=>(g _ _).trans (a.present _ m)⟩

theorem Untouched.current (f:Untouched h₀ h₁ work slot) (sm:Small b 66)
    (a:Current h₀ N now):Current h₁ N now:=by
  have g:=f.plane 8 (sm.down (by decide)) (by decide)
  exact ⟨fun i m=>(g _ _).trans (a.active _ m),fun i m=>(g _ _).trans (a.pin _ m),
    fun i m=>(g _ _).trans (a.marks _ m),fun i m=>(g _ _).trans (a.idle _ m)⟩

theorem Untouched.live (f:Untouched h₀ h₁ work slot) (sm:Small b 66)
    (a:Live h₀ N now.line.desk.s):Live h₁ N now.line.desk.s:=by
  have g:=f.plane 8 (sm.down (by decide)) (by decide)
  refine ⟨fun j sj=>?_,fun i p=>?_,a.room⟩
  · rw [g];exact a.toTable j sj
  unfold Low32.Chrono.Relay.parent Low32.Chrono.Relay.key
  rw [g];exact a.valid _ p

theorem Untouched.archive (f:Untouched h₀ h₁ work slot) (sm:Small b 66)
    (a:Archived h₀ initial base (N+1)) (ne:slot≠4):
    Archived h₁ initial base (N+1):=by
  have top:=f.keep 13 (sm.down (by decide)) 0 (sm.down (by decide)) 3 (sm.down (by decide))
    (by intro _ _ i hi;omega)
  exact ⟨top.trans a.anchor,fun i hi=>(f.column sm 4 (by decide) (Ne.symm ne) _).trans (a.whereAt _ hi)⟩

theorem liftFocus (e:Intact V M m V' M') (le:m≤n)
    (p:Focused sc u now V M dec m l):Focused sc u now V' M' dec n l:=by
  obtain ⟨a,b⟩:=e l p.live
  refine ⟨Nat.lt_of_lt_of_le p.live le,?_⟩
  rw [a,b];exact p.value

theorem exportPool (s:Pool H sc u old now V M dec m N l A)
    (e:Intact V M m V' M') (le:m≤n) (f:Untouched H.main D.main work slot) (sm:Small b 66)
    (ne:slot≠1):Pool D sc u old now V' M' dec n N l A:=by
  have c:=f.column sm 1 (by decide) (Ne.symm ne)
  exact ⟨f.taken sm s.photo,f.current sm s.map,f.live (now:=now) sm s.live,
    fun i h=>e.label le (s.sender _ h),liftFocus e le s.origin,
    fun i h=>(c _).trans (s.sig _ h),(c _).trans s.pin⟩

def chargeOf (sc:Scalars P) (u:Input F P) (now:Sheet F P) (dec:Coord→Option Nat):Target:=
  fun V M m i k=>Label sc (Ground u) V M dec m k (now.book.p i)
def paidRate (r w L:Nat):=1000+birthFee r w L

theorem paid (C:Codec F f) (I:InputROM b f) (σ:State b f)
    (tr:Case sc u final old now) (en:Enabled T sc u old) (en':Enabled T sc u now)
    (wt:WordSize.Axis.Integers sc u W) (fit:maxPrice u W≤K)
    (cover:WordRoll.Covers dec (grand u)) (s:Pool H sc u old now V M dec m N l A)
    (space:Small b N) (bound:∀i∈axes old,i<N) (room:RoomFor b 2 1 K w 1 1) (sm:Small b L):
    Actor C I σ (Result H.main V M m 0 (jobs final old now) (chargeOf sc u now dec))
      (jobs final old now) (choose final) payment N r w K L (paidRate r w L):=by
  refine print (by decide) (fun p e=>e.label (Nat.le_succ _) p) ?_ ?_
  · intro D i l f c idx
    exact selected c idx (H:=D) (f.taken c.space s.photo) (f.current c.space s.map) l final
  intro D V' M' i n lin le int fr key fit₀ pub tb front tail pc
  have pool:=exportPool s int le fr pub.fixed.space (by decide)
  obtain ⟨J,q,V₁,M₁,t,c,a,b,f,v,z⟩:=paymentAt (C:=C) (I:=I) (σ:=σ)
    tr en en' wt fit cover pool lin key space bound front tail (pc.down (by rw [sizePayment];omega))
    tb pub room (sm.down fit₀)
  have f₀:=feeGrow (r:=r) (w:=w) (k:=2) (Nat.le_of_lt fit₀)
  exact ⟨J,q,V₁,M₁,t,by unfold paidRate birthFee at *;omega,a,b,⟨f.row,f.other⟩,v,z⟩


open Account.Rise (row rowRead)

def pairable (initial:Sheet F P) (i:Nat):Bool :=
  (initial.book.cs.any fun k=>initial.book.stalk k=i)
def pairTest:=Expr.test (row (.reg .old) 4) .zero (.reg .labels)
def pairSel (init:Bool):=andE (if init then nowIdle else choose false) pairTest
def pairs (init:Bool) (initial old now:Sheet F P) (i:Nat):=
  (if init then latent now i else jobs false old now i) && pairable initial i
def pricePair (sc:Scalars P) (u:Input F P) (initial now:Sheet F P) (buf:Nat→Nat→Int)
    (dec:Coord→Option Nat):Target:=
  fun V M m i k=>Offset sc u initial buf V M dec m k i (now.book.p i)

theorem pairable_iff (initial:Sheet F P) (i:Nat):
    pairable initial i=true ↔ ∃k∈initial.book.cs,initial.book.stalk k=i:=by simp [pairable]

theorem pairHit {init:Bool} (y:pairs init initial old now i=true):
    (i∈axes now ∧ raw now.line i=.idle) ∧ ∃k∈initial.book.cs,initial.book.stalk k=i:=by
  obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp y
  refine ⟨?_,(pairable_iff _ _).mp v⟩
  cases init
  · obtain ⟨ch,r⟩:=(normal _ _ _).mp u
    exact ⟨(List.mem_filter.mp ch).1,r⟩
  exact _root_.of_decide_eq_true (show latent now i=true from u)

theorem testPair (cn:Const ρ) (idx:atReg ρ .old (i+1:Nat))
    (ar:Archived H.main initial base (N+1)) (pos:0<base) (lim:i<N):
    Reads H.main ρ pairTest (bit (pairable initial i)):=by
  have u:=rowRead (H:=H) cn (slot:=4) (by decide) (Reads.reg idx)
  rw [ar.whereAt i (by omega)] at u
  cases p:pairable initial i
  · rw [ite_eq_right (fun e=>Bool.noConfusion (p.symm.trans ((pairable_iff _ _).mpr e)))] at u
    exact u.yes .zero
  rw [ite_eq_left ((pairable_iff _ _).mp p)] at u
  exact u.no (by unfold Centers.receipt;omega) (.reg cn.one)

def pairRate (r w L:Nat):=2146+Dynamic.fee r w L 3

theorem paired (C:Codec F f) (I:InputROM b f) (σ:State b f)
    (init:Bool) (past:Enabled T sc u initial) (en:Enabled T sc u now)
    (wt:WordSize.Axis.Integers sc u W) (fit:3*maxPrice u W≤K)
    (bank:Raw.LowBank sc (grand u) initial.book buf) (cover:WordRoll.Covers dec (grand u))
    (map:Current H.main N now) (photo:init=false→Taken H.main old N)
    (ar:Archived H.main initial base (N+1)) (pos:0<base)
    (regs:Centers.Bank sc u initial V M dec m base)
    (rawFee:∀i∈axes now,raw now.line i=.idle →
      ∃k:Nat,get H.main .gram 13 (i+1) 0=k ∧ Label sc (Ground u) V M dec m k (now.book.p i))
    (room:RoomFor b 3 1 K w 1 1) (sm:Small b L):
    Actor C I σ (Result H.main V M m 3 (pairs init initial old now) (pricePair sc u initial now buf dec))
      (pairs init initial old now) (pairSel init) Centers.adjust N r w K L (pairRate r w L):=by
  refine print (by decide) (fun p e=>Centers.Offset.keep p e (Nat.le_succ _)) ?_ ?_
  · intro D i lim f c idx
    have now':=f.current c.space map
    have pr:=testPair (H:=D) c idx (f.archive c.space ar (by decide)) pos lim
    cases init
    · exact (selected c idx (H:=D) (f.taken c.space (photo rfl)) now' lim false).conj pr
    exact (readCurrent c idx (H:=D) now' lim).conj pr
  intro D V' M' i n lin le int fr key fit₀ pub tb front tail pc
  obtain ⟨⟨mi,sl⟩,k,mk,eq⟩:=pairHit key
  obtain ⟨d,a,p⟩:=rawFee i mi sl
  have e:=(fr.column pub.fixed.space 0 (by decide) (by decide) _).trans a
  obtain ⟨J,q,V₁,M₁,t,c,a,b,f,v,z⟩:=Centers.adjustAt (C:=C) (I:=I) (σ:=σ)
    (regs.keep int le) past en bank cover mi sl mk eq (int.live le p.toResident)
    wt fit front tail (pc.down (by change _≤front.length+23;omega)) tb pub
    (fr.archive pub.fixed.space ar (by decide)) (by omega) e room (sm.down fit₀)
  have f₀:=feeGrow (r:=r) (w:=w) (k:=3) (Nat.le_of_lt fit₀)
  exact ⟨J,q,V₁,M₁,t,by unfold pairRate;omega,a,b,Single.putAt pub (by decide) f,v,z⟩

#print axioms paired

#print axioms paid
end Cycle
end Bias.Pay
end WordRAM.Native
