import WordFieldBirthRead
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

open Reopen.Gauge
open WordOrbit.Raw.Birth (Marked)
/-- The address labels used by the loop. They are read at ordinary scalar
indices, never through a retained sorted/virtual table. -/
structure Layout (H:File b) (z old:Sheet F P) (base d:Nat) (tag ctr:Nat→Nat) :Prop where
  anchor:get H.main .gram 13 0 3=base
  focus:get H.main .gram 13 0 1=d
  price:∀i∈axes old,WordOrbit.raw old.line i=.idle→get H.main .gram 13 (i+1) 0=tag i
  paired:∀i∈axes old,WordOrbit.raw old.line i=.idle→
    (∃k∈z.book.cs,z.book.stalk k=i)→get H.main .gram 13 (i+1) 3=ctr i
  tip:∀i∈axes old,(∃k∈z.book.cs,z.book.stalk k=i)→get H.main .gram 13 (i+1) 4=base+oldTip z i

theorem idlePair (en:Enabled T sc u old) (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (cover:WordRoll.Covers dec (grand u)) (size:Small b m)
    (mi:i∈axes old) (sl:role old i=.idle)
    (book:Archive H.main old N) (layout:Layout H z old base d tag ctr)
    (c:Const ρ) (ix:atReg ρ .old (i+1:Nat)):
    let p:=addressPair old base tag ctr i
    Reads H.main ρ aIdle p.1 ∧ Reads H.main ρ bIdle p.2:=by
  obtain ⟨_,dm,di,_⟩:=Raw.Affine.center en.reached.authorized.1 mi sl
  have idle:=(Raw.rest en.reached.authorized.1 dm di).1
  have e:=readSame c ix book mi
  dsimp only [addressPair]
  split
  · next hit=>
    rw [decide_eq_true hit] at e
    have t:=rowRead (H:=H) c (slot:=0) (by decide) (.reg ix)
    rw [layout.price _ mi (by rw [hit];exact idle)] at t
    exact ⟨e.no (by decide) .zero,e.no (by decide) t⟩
  next ne=>
    rw [decide_eq_false ne] at e
    obtain ⟨k,mk,eq,h,_⟩:=record.fixed.reachable a₀ en st bank cover mi sl ne
    have t:=rowRead c (slot:=3) (by decide) (shown c ix book mi)
    rw [layout.paired _ dm idle ⟨k,mk,eq⟩] at t
    exact ⟨e.yes (readBase c ix layout.anchor (size.down (by omega))),e.yes t⟩

theorem markedTag (rd:Ready sc u old) (off:role old i≠.plus)
    (mi:i∈axes old) (book:Archive H.main old N)
    (c:Const ρ) (ix:atReg ρ .old (i+1:Nat)):
    Reads H.main ρ marked (bit (decide (role old (boss old i)=.plus))) ∧
    (role old (boss old i)=.plus ↔ Marked old.line i):=by
  have e:=seeRead c (slot:=15) (by decide) (prior c (shown c ix book mi))
  have dm:boss old i∈axes old:=by
    unfold boss
    cases h:old.line.mark (old.line.desk.s.g.block i) with
    | none=>exact mi
    | some d=>exact (rd.state.mounted.st.escrow.marks _ _ h).1
  rw [book.plus _ dm] at e
  refine ⟨e,?_⟩
  unfold boss Marked
  cases h:old.line.mark (old.line.desk.s.g.block i) <;> simp [role] at off ⊢
  exact off

theorem pointer (rd:Ready sc u old) (st:Raw.Stable z.book old)
    (own:old.line.mark (old.line.desk.s.g.block i)=some sender)
    (plus:role old sender=.plus):
    ∃k∈z.book.cs,z.book.stalk k=sender:=by
  have v:=rd.state.mounted.st
  obtain ⟨k,mk,eq,_,_⟩:=Signed.markTop v own
  change old.book.stalk k=sender at eq
  have marker:=v.escrow.marks _ _ own
  have wh:=(v.escrow.toNetwork.stalk mk).2.1
  rw [eq] at wh
  obtain ⟨m₀,s,l⟩:=st.1 k mk (by
    rintro ⟨_,e,me,minus⟩
    have de:=Option.some.inj (own.symm.trans ((congrArg old.line.mark
      (marker.2.1.symm.trans wh)).trans me))
    exact ParityGuard.Role.noConfusion (plus.symm.trans ((congrArg old.line.desk.s.g.role de).trans minus))
  )
  exact ⟨k,m₀,by unfold Books.stalk at eq ⊢;rwa [s,l] at eq⟩

#print axioms idlePair
#print axioms markedTag
#print axioms pointer
end Rise
end Account
end Bias
end WordRAM.Native
