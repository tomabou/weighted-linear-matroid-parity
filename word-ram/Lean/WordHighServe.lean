import WordHighStanding
import WordHighQuotes
import WordGiftStanding
import WordGaugeDecoder
namespace WordRAM.Native.Virtual.Feed
open Ordinary WordGram Lean.Grind
open WordRAM.Alias (Registry)
open WordWide (lit)
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Low32 (Const)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1600000
variable {b f r w m i j n K s p N t l q : Nat} {ρ : Env b} {h g : Mem b}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {H D J : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {L R : Nat→Nat} {V:Store} {M:Nat→Int}


open Low32.Chrono Low32.Chrono.Tint
open Low32.Ingest (bit dir)
open ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit.Address (axes)
open WordClockMin (role)
open WordOrbit.Raw.Affine (boss)
open Centers (addressPair)
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {z:Nat→Nat} {base:Nat}
  {e e':Expr} {a:Bool} {b₁ b₂:Int}

variable {A:Map}

open WordAudit.Clock (Equipped)
open WordAudit.Clock.Cuts (launch)
open PortController (grand)
open WordOrbit.Raw (Stable LowBank)
open Alarm (Label Ground)
open Stitch (Resident)
variable {dec:Coord→Option Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
  {lane side:Bool} {T:TensorBlocks.Table} {X:ParityPrice.Lex P}


open WordOrbit
open PortBill (physical)
open Bias (Focused)
open Bias.Account (Ledger)
open Bias.Pay (Current)
open Bias.Pay.Cycle (Fixed labelAtRow assignedAt)
open Consult.Track.Flow.Grow (Standing digits)
open Centers (Archived)
variable {d:Nat} {name:Nat→Nat}

open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (History)
open FieldCPU.Gift.Restore (highRows highWidth)
open Low32.Salary.Gather (desc)
theorem historyKept {s:Sheet F P} {inp:Input F P} {B:File b} (hist : History H sc inp s V M m d)
    (sm : Small b 66)
    (high : keep H.main B.main) :
    History B sc inp s V M m d:=by
  have h:=high 13 (sm.down (by decide)) (by decide)
  have q:=high 28 (sm.down (by decide)) (by decide)
  have r:=hist.photo
  have u:=hist.ledger
  refine ⟨?_,hist.focus,⟨?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩,(h _ _).trans hist.head⟩
  · obtain ⟨z,u,base,t,c,a,k,b,p,w⟩:=hist.prior
    exact ⟨z,u,base,t,c,a,k,b,p,(h _ _).trans w.anchor,(h _ _).trans w.focus,
      fun i mi s=>(h _ _).trans (w.price i mi s),fun i mi s y=>(h _ _).trans (w.paired i mi s y),
      fun i mi y=>(h _ _).trans (w.tip i mi y)⟩
  · intro i a z;unfold Bias.Account.Seen;rw [h,h];exact u.send _ a z
  · intro k mk;unfold Bias.Account.Seen;rw [h];exact u.price _ mk
  · exact fun i m=>(q _ _).trans (r.plus _ m)
  · exact fun i m=>(q _ _).trans (r.idle _ m)
  · exact fun i m=>(q _ _).trans (r.mark _ m)
  · exact fun i m j a e=>(q _ _).trans (r.prev _ m j a e)
  exact fun i m=>(q _ _).trans (r.present _ m)


theorem actualCurrent (en:Enabled T sc u x)
    (flags:Flags H.main (physical u.n) x.line.desk)
    (active:Present H.main (physical u.n) (axes x))
    (marks:Marker.Stored H.main x.line):
    Current H.main (physical u.n) x:=by
  refine ⟨active,flags.rows,marks,?_⟩
  intro i mi
  obtain ⟨f,v,g⟩:=flags.role
  have h:=(v i ((Packed.high en.legal en.reached).2 i mi)).2.2
  rw [g _ mi] at h
  exact h

theorem validDigits (u:Input F P): WordRoll.Covers (digits u) (grand u):=by
  intro c j e
  unfold digits desc at e
  split at e
  · next lt=>have:=Option.some.inj e;omega
  contradiction

def quoteBill (m p N:Nat):=512+26*m+273*rows p N+2300*N

theorem serve (en:Enabled T sc u x)
    (hist:History H sc u x V M m d)
    (flags:Flags H.main (physical u.n) x.line.desk)
    (active:Present H.main (physical u.n) (axes x))
    (marks:Marker.Stored H.main x.line)
    (bound:∀i∈axes x,name i<physical u.n)
    (decoded:∀i∈axes x,Decode.Data H.main x.line name i)
    (max:Small b (8*K)) (room:Room b 8 1 16 (highWidth u))
    (tb:TripleTable H V M m (highRows u) (highWidth u) K)
    (pos:atReg H.env .hit m) (words:Small b 66)
    (num:Probe.index σ 19=physical u.n) (start:Probe.index σ 20=p)
    (size:Small b (rows p (physical u.n))) (lo:m≤p)
    (front tail:List Code) (pc:Small b (front.length+17)):
    let N:=physical u.n
    ∃D q L R A,Run C I (front++script front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+18))) q ∧
      q≤quoteBill m p N ∧ A.name=name ∧ A.origin=d ∧
      StateOf D V M m (highRows u) (highWidth u) K L R (rows p N) ∧
      Quoted sc u x A D (digits u) m (highRows u) (highWidth u) K p N V M L R ∧
      History D sc u x V M m d ∧ Slots D.main N m x A ∧
      Register D m (rows p N) (rows p N) ∧ keep H.main D.main ∧ D.aux .gram=H.aux .gram ∧
      D.env .blk=H.env .blk ∧ D.env .dig=H.env .dig:=by
  have st:Standing H sc u x V M m d:=⟨hist.prior,hist.focus,hist.ledger⟩
  have valid:=validDigits u
  have cur:=actualCurrent en flags active marks
  obtain ⟨z,buf,A,eq,org,loc,cr⟩:=fromLedger en st valid cur flags.role bound decoded
  have sz:=(WordAudit.blockDims (WordAudit.sizes en.legal).1).2.2.1
  obtain ⟨D,q,L,R,go,cost,table,ok,reg,fr,e,f,g⟩:=quotes (C:=C) (I:=I) loc cr en
    (Low32.Salary.Gather.order sz) valid max room tb pos words num start size lo front tail pc
  exact ⟨D,q,L,R,A,go,cost,eq,org,table,ok,historyKept hist words fr,loc.move fr words,reg,fr,e,f,g⟩

#print axioms serve
end WordRAM.Native.Virtual.Feed
