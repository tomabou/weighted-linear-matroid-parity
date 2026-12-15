import WordHighPass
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

def reset:List Code:=[.lit .old 1,.lit .blk 0,.lit .dig 0,.lit .labels 1,.lit .scale (-1)]
def native (pc header:Nat) (op:Expr) (body:List Code):=reset++codeAt (pc+5) header op body
theorem nativeSize: (native pc header op body).length=body.length+10:=by
  rw [native,List.length_append,length];change 5+_=_;omega

theorem startAt {front:List Code} (pc:Small b (front.length+4))
    (tb:TripleTable H V M m r w K) (sm:Small b 66) (dst:atReg H.env .hit m) (tail:List Code):
    ∃B,Run C I (front++reset++tail) (atPC σ H front.length) (.step (atPC σ B (front.length+5))) 5 ∧
      TripleTable B V M m r w K ∧ Published B 0 m ∧ B.main=H.main:=by
  let H₁:=save H .old 1
  let H₂:=save H₁ .blk 0
  let H₃:=save H₂ .dig 0
  let H₄:=save H₃ .labels 1
  let H₅:=save H₄ .scale (-1)
  have ent (j:Nat) (l:j<5):=WordBootCell.embedded front reset tail j l
  have fit (j:Nat) (l:j<5):=pc.down (show front.length+j≤front.length+4 by omega)
  have s:Fits b 1:=sm.down (by decide)
  have z:Fits b 0:=sm.down (by decide)
  have n:Fits b (-1):=sm.down (by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old) (fit 0 (by decide)) (ent 0 (by decide)) s
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H₁) (dst:=.blk) (fit 1 (by decide)) (ent 1 (by decide)) z
  have t₂:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H₂) (dst:=.dig) (fit 2 (by decide)) (ent 2 (by decide)) z
  have t₃:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H₃) (dst:=.labels) (fit 3 (by decide)) (ent 3 (by decide)) s
  have t₄:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H₄) (dst:=.scale) (fit 4 (by decide)) (ent 4 (by decide)) n
  exact ⟨H₅,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.one t₄)))),
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,⟨⟨ownEnv H .old s,dst,
     ownEnv H₁ .blk z,ownEnv H₂ .dig z⟩,ownEnv H₃ .labels s,ownEnv H₄ .scale n,sm⟩,rfl⟩

theorem run (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (fit:Small b (N+1)) (sm:Small b 66) (hit:atReg H.env .hit m)
    (act:Actor C I σ (Result H.main V M m slot work Y) work op body N r w K L fee)
    (free:m+numberOf work N≤L)
    (front tail:List Code) (room:Small b (front.length+body.length+9)):
    ∃D q V' M',Run C I (front++native front.length header op body++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+(body.length+10)))) q ∧
      q≤5+tariff work op N fee ∧
      TripleTable D V' M' (m+numberOf work N) r w K ∧ Published D N (m+numberOf work N) ∧
      Result H.main V M m slot work Y N (m+numberOf work N) V' M' D.main:=by
  obtain ⟨B,t,g,p,h⟩:=startAt (C:=C) (I:=I) (σ:=σ) (front:=front) (room.down (by omega))
    tb sm hit (codeAt (front.length+5) header op body++tail)
  have ini:Result H.main V M m slot work Y 0 m V M B.main:=by rw [h];apply beginAt
  have eq:(front++reset).length=front.length+5:=by rw [List.length_append];rfl
  obtain ⟨D,q,V',M',v,le,a,b,j,_⟩:=all p g len fit act ini free (front++reset) tail
    (room.down (by rw [eq];omega))
  rw [eq,show front.length+5+3+body.length+2=front.length+(body.length+10) by omega] at v
  simp only [native,List.append_assoc] at t v ⊢
  exact ⟨D,_,V',M',t.append v,by omega,a,b,j⟩


def labelAtRow (h:Mem b) (slot i:Nat):=(get h .gram 13 (i+1) slot).toNat
theorem assignedAt (e:get h₀ .gram 13 (i+1) slot=k):
    labelAtRow h₀ slot i=k:=by simp [labelAtRow,e]

def Fixed (sc:Scalars P) (u:Input F P) (initial now:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m base:Nat) (h:Mem b):Prop:=
  Centers.Assembled sc u initial now buf V M dec m base (labelAtRow h 0) (labelAtRow h 3) ∧
  (∀i∈axes now,raw now.line i=.idle→get h .gram 13 (i+1) 0=labelAtRow h 0 i) ∧
  (∀i∈axes now,raw now.line i=.idle→(∃k∈initial.book.cs,initial.book.stalk k=i)→
    get h .gram 13 (i+1) 3=labelAtRow h 3 i)

structure Pending (sc:Scalars P) (u:Input F P) (init:Bool) (initial old now:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m base:Nat) (h:Mem b):Prop where
  fixed:Centers.Bank sc u initial V M dec m base
  rawFee:∀i∈axes now,raw now.line i=.idle →
    ∃k:Nat,get h .gram 13 (i+1) 0=k ∧ Label sc (Ground u) V M dec m k (now.book.p i)
  partialFee:∀i∈axes now,raw now.line i=.idle → (∃k∈initial.book.cs,initial.book.stalk k=i) →
    pairs init initial old now i=false →
    ∃k:Nat,get h .gram 13 (i+1) 3=k ∧ Offset sc u initial buf V M dec m k i (now.book.p i)

theorem pendingStart (regs:Centers.Bank sc u initial V M dec m base)
    (rows:∀i∈axes initial,∃k:Nat,get h₀ .gram 13 (i+1) 0=k ∧ Label sc (Ground u) V M dec m k (initial.book.p i)):
    Pending sc u true initial initial initial buf V M dec m base h₀:=by
  refine ⟨regs,fun i mi _=>rows i mi,?_⟩
  intro i mi sl old ch
  simp [pairs,(pairable_iff _ _).mpr old,latent,mi,sl] at ch

theorem noUpdate (tr:Debit ok G post' E bill) (mi:i∈axes post') (sl:raw post'.line i=.idle)
    (no:jobs false a post' i=false):
    i∈axes a ∧ raw a.line i=.idle ∧ post'.book.p i=a.book.p i:=
  retained tr mi sl (fun z=>Bool.noConfusion (no.symm.trans ((normal _ _ _).mpr ⟨z,sl⟩)))

theorem pendingNext (tr:Debit ok G post' E bill)
    (prev:Fixed sc u initial a buf V M dec m base h₀)
    (r:Result h₀ V M m 0 (jobs false a post') (chargeOf sc u post' dec) N n V' M' h₁)
    (sm:Small b 66) (size:Small b N) (bound:∀i∈axes post',i<N):
    Pending sc u false initial a post' buf V' M' dec n base h₁:=by
  have old:=prev.1
  refine ⟨old.fixed.keep r.data r.more,?_,?_⟩
  · intro i mi sl
    cases q:jobs false a post' i with
    | true=>exact r.upto i (bound i mi) q
    | false=>
      obtain ⟨ax,p,eq⟩:=noUpdate tr mi sl q
      have kept:=r.same.keep 13 (sm.down (by decide)) (i+1) (size.down (bound i mi))
         0 (sm.down (by decide)) (by intro _ _ j e;rw [show j=i by omega];exact q)
      exact ⟨_,kept.trans (prev.2.1 i ax p),by rw [eq];exact r.data.label r.more (old.raw i ax p)⟩
  intro i mi sl a₁ nf
  have q:jobs false a post' i=false:=by simpa [pairs,(pairable_iff _ _).mpr a₁] using nf
  obtain ⟨ax,p,eq⟩:=noUpdate tr mi sl q
  obtain ⟨k,mk,e⟩:=a₁
  have kept:=r.same.column sm 3 (by decide) (by decide) (i+1)
  exact ⟨_,kept.trans (prev.2.2 i ax p ⟨k,mk,e⟩),by rw [eq];exact (old.group _ ax p _ mk e).keep r.data r.more⟩

theorem issued {init:Bool} (p:Pending sc u init initial old now buf V M dec m base h₀)
    (r:Result h₀ V M m 3 (pairs init initial old now) (pricePair sc u initial now buf dec)
        N n V' M' h₁)
    (sm:Small b 66) (size:Small b N) (bound:∀i∈axes now,i<N):
    Fixed sc u initial now buf V' M' dec n base h₁:=by
  have paid (i:Nat) (mi:i∈axes now) (sl:raw now.line i=.idle):
      get h₁ .gram 13 (i+1) 0=labelAtRow h₁ 0 i ∧
      Label sc (Ground u) V' M' dec n (labelAtRow h₁ 0 i) (now.book.p i):=by
    obtain ⟨k,e,v⟩:=p.rawFee i mi sl
    have eq:=(r.same.column sm 0 (by decide) (by decide) _).trans e
    rw [assignedAt eq]
    exact ⟨eq,r.data.label r.more v⟩
  have group (i:Nat) (mi:i∈axes now) (sl:raw now.line i=.idle) (oldbud:∃k∈initial.book.cs,initial.book.stalk k=i):
      get h₁ .gram 13 (i+1) 3=labelAtRow h₁ 3 i ∧
      Offset sc u initial buf V' M' dec n (labelAtRow h₁ 3 i) i (now.book.p i):=by
    cases q:pairs init initial old now i with
    | true=>
      obtain ⟨k,e,v⟩:=r.upto i (bound i mi) q
      rw [assignedAt e]
      exact ⟨e,v⟩
    | false=>
      obtain ⟨k,e,v⟩:=p.partialFee i mi sl oldbud q
      have eq:=(r.same.keep 13 (sm.down (by decide)) (i+1) (size.down (bound i mi))
        3 (sm.down (by decide)) (by intro _ _ j x;rw [show j=i by omega];exact q)).trans e
      rw [assignedAt eq]
      exact ⟨eq,v.keep r.data r.more⟩
  exact ⟨⟨p.fixed.keep r.data r.more,fun i m a=>(paid i m a).2,
      fun i m a k mk e=>(group i m a ⟨k,mk,e⟩).2⟩,
    fun i m a=>(paid i m a).1,fun i m a z=>(group i m a z).1⟩

theorem allRaw (old:Fixed sc u initial a buf V M dec m base h₀)
    (r:Result h₀ V M m 0 (jobs true a a) (chargeOf sc u a dec) N n V' M' h₁)
    (sm:Small b 66) (size:Small b N) (bound:∀i∈axes a,i<N):
    ∀i∈axes a,get h₁ .gram 13 (i+1) 0=labelAtRow h₁ 0 i ∧
      Label sc (Ground u) V' M' dec n (labelAtRow h₁ 0 i) (a.book.p i):=by
  intro i mi
  by_cases eq:raw a.line i=.idle
  · have q:jobs true a a i=false:=by simp [jobs,alter,isHot,mi,eq]
    have e:=(r.same.keep 13 (sm.down (by decide)) (i+1) (size.down (bound i mi))
      0 (sm.down (by decide)) (by intro _ _ j x;rw [show j=i by omega];exact q)).trans (old.2.1 i mi eq)
    rw [assignedAt e]
    exact ⟨e,r.data.label r.more (old.1.raw i mi eq)⟩
  obtain ⟨k,e,v⟩:=r.upto i (bound i mi) ((terminal _ _ _).mpr ⟨mi,eq⟩)
  rw [assignedAt e]
  exact ⟨e,v⟩
#print axioms pendingNext
#print axioms issued
#print axioms allRaw

#print axioms run
end Cycle
end Bias.Pay
end WordRAM.Native
