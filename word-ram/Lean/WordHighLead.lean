import WordHighAdjust
import WordFieldBirthRead
import WordFieldRosterAssigned
import WordBiasLookup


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

def leads (a:Sheet F P) (i:Nat) :=
  (∃j,a.line.desk.s.g.role j=.plus ∧ a.line.desk.s.g.block j=a.line.desk.s.g.block i) ∧
  ∃r,a.line.desk.s.prev (a.line.desk.s.g.block i)=some r

theorem newLead (tr:Debit ok G post' E bill) (mi:i∈axes post') (fresh:i∉axes a):leads post' i:=by
  obtain ⟨gate,pa,_,_,_⟩:=Stamp.canonical tr
  have ends: i∈Stamp.domain u post'.book post'.book.cs:=(Stamp.full tr.after).mem_iff.mp mi
  rcases List.mem_append.mp ends with real|art
  · exact False.elim (fresh ((Stamp.full ok).mem_iff.mpr (List.mem_append.mpr (.inl real))))
  obtain ⟨pair,p,on⟩:=ParityTight.ends_iff.mp art
  obtain ⟨k,mk,e⟩:=List.mem_map.mp p
  subst pair
  have nw:k∉Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill):=by
    intro surv
    have old:=Stamp.sub a.book.cs (Stamp.Snapshot.loss a bill) surv
    have l:=(pa.keep _ surv).2
    rw [l] at on
    obtain ⟨le,ri⟩:=ok.state.mounted.st.escrow.axes old
    grind
  have v:=attached tr mk nw
  have eq:post'.line.desk.s.g.block (tip post'.book k)=post'.line.desk.s.g.block i:=by
    have both:=tr.after.state.mounted.st.escrow.inner _ mk
    unfold tip
    split <;>grind
  unfold leads
  rw [←eq]
  exact ⟨v.witness,v.before⟩

theorem oldLead (en:Enabled T sc u a) (mi:i∈axes a) (minus:raw a.line i=.minus):leads a i:=by
  have rd:=en.reached.authorized.1
  have rest:=WordRelative.Signed.reached en.big en.even en.legal en.reached
  obtain ⟨j,r,hj,pr,eq⟩:=donorEntry rd.state.toRoundInvariant rest mi minus
  have same: a.line.desk.s.g.block i=a.line.desk.s.g.block j:=by
    have gt:=(WordRelative.Signed.cat rd.state.toRoundInvariant).entrance hj pr
    rw [←eq,Book.entry,gt.2]
  exact ⟨⟨j,hj,same.symm⟩,r,by rw [same];exact pr⟩

theorem priorParent (f:Archive H.main a N) (mi:i∈axes a) (ld:leads a i):
    get H.main .gram 28 4 i=parent a.line i:=by
  obtain ⟨⟨j,hj,e⟩,r,p⟩:=ld
  rw [f.prev i mi j hj e,parent,Station.father,p];rfl

theorem liveParent (l:Live H.main N a.line.desk.s) (ld:leads a i):
    get H.main .gram 8 4 (a.line.desk.s.g.block i+1)=parent a.line i:=by
  obtain ⟨⟨j,hj,e⟩,r,p⟩:=ld
  have v:=l.valid _ hj
  have rm:=l.room _ hj
  rw [e] at v rm
  rw [p] at v
  rw [l.toTable.read rm,parent,Station.father,p]
  exact congrArg Nat.cast v

#print axioms priorParent
#print axioms liveParent
end Bias.Pay
end WordRAM.Native
