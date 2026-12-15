import WordHighRise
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

theorem stand (en:Enabled T sc u x)
    (prior:Ready sc u initial) (st:Stable initial.book x)
    (bank:LowBank sc (grand u) initial.book buf)
    (fix:Fixed sc u initial x buf V M (digits u) m base H.main)
    (arch:Archived H.main initial base (physical u.n+1))
    (log:Ledger H sc u x V M (digits u) m [])
    (focus:Focused sc u x V M (digits u) m d)
    (mark:get H.main .gram 13 0 1=d):
    Standing H sc u x V M m d:=by
  refine ⟨⟨initial,buf,base,_,_,prior,st,bank,fix.1,arch.anchor,mark,fix.2.1,fix.2.2,?_⟩,
    focus,log⟩
  intro i mi ex
  have lt:=(Packed.high en.legal en.reached).2 i mi
  have h:=arch.whereAt i (by omega)
  rw [ite_eq_left ex] at h
  simpa [Centers.receipt] using h

def roster (h:Mem b) (name tag ctr:Nat→Nat) (base d:Nat):Map:=
  ⟨name,tag,ctr,labelAtRow h 2,labelAtRow h 1,base,d⟩

theorem fromLedger (en:Enabled T sc u x) (s:Standing H sc u x V M m d)
    (cover:WordRoll.Covers (digits u) (grand u))
    (current:Current H.main (physical u.n) x)
    (model:Model H.main (physical u.n) x.line.desk)
    (bound:∀i∈axes x,name i<physical u.n)
    (decoded:∀i∈axes x,Decode.Data H.main x.line name i):
    ∃initial buf A,A.name=name ∧ A.origin=d ∧
      Slots H.main (physical u.n) m x A ∧ Credits sc u initial x buf V M (digits u) m A:=by
  obtain ⟨initial,buf,base,tag,ctr,a,st,bank,maps,layout⟩:=s.prior
  let A:=roster H.main name tag ctr base d
  have al:=(Packed.high en.legal en.reached).2
  have rd:=en.reached.authorized.1
  have heart:∀i,role x i=.plus→
      get H.main .gram 13 (i+1) 2=A.half i ∧ get H.main .gram 13 (i+1) 1=A.full i ∧
      Label sc (Ground u) V M (digits u) m (A.full i) (launch sc x i false) ∧
      Label sc (Ground u) V M (digits u) m (A.half i) (launch sc x i true):=by
    intro i pl
    obtain ⟨⟨j,e,f⟩,k,g,h⟩:=s.ledger.send i pl (by simp)
    have u:A.half i=k:=assignedAt g
    have v:A.full i=j:=assignedAt e
    rw [u,v]
    exact ⟨g,e,f,h⟩
  refine ⟨initial,buf,A,rfl,rfl,?_,a,st,bank,maps,fun _ pl=>(heart _ pl).2.2,s.focus⟩
  refine ⟨layout.anchor,layout.focus,current.active,fun i mi=>⟨al i mi,bound i mi⟩,
    fun i mi=>(decoded _ mi).fwd,fun i mi=>(decoded _ mi).inv,?_,current.idle,?_,current.marks,
    fun i _ pl=>⟨(heart i pl).1,(heart i pl).2.1⟩,?_,?_,?_,s.focus.live⟩
  · intro i mi
    obtain ⟨f,v,g⟩:=model
    have h:=(v i (al i mi)).1
    rw [g _ mi] at h
    exact h
  · intro i mi
    have e:=current.pin i (al i mi)
    rw [number,ite_eq_left mi] at e
    exact e
  · intro i mi idle eq
    obtain ⟨_,dm,di,_⟩:=WordOrbit.Raw.Affine.center rd mi idle
    exact layout.price _ mi (by rw [eq];exact (WordOrbit.Raw.rest rd dm di).1)
  · intro i mi idle ne
    obtain ⟨_,dm,di,_⟩:=WordOrbit.Raw.Affine.center rd mi idle
    obtain ⟨k,mk,eq,_⟩:=maps.fixed.reachable a en st bank cover mi idle ne
    exact layout.paired _ dm (WordOrbit.Raw.rest rd dm di).1 ⟨k,mk,eq⟩
  intro i mi
  have z:=maps.fixed.zero.live
  by_cases pl:role x i=.plus
  · rw [entry,second,ite_eq_left pl,ite_eq_left pl]
    exact ⟨(heart _ pl).2.2.2.live,z,(heart _ pl).2.2.1.live⟩
  rw [entry,second,ite_eq_right pl,ite_eq_right pl]
  by_cases idle:role x i=.idle
  · rw [ite_eq_left idle]
    have e:=maps.live a en st bank cover mi idle
    exact ⟨e.1,e.2,z⟩
  rw [ite_eq_right idle]
  exact ⟨z,z,z⟩
#print axioms stand
#print axioms fromLedger
end WordRAM.Native.Virtual.Feed
