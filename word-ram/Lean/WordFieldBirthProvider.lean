import WordFieldBirthShield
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

/-- Monotone closure under just the two high-row writes done by this loop.
The theorem below derives this from the on-entry pre/post books. -/
def Provider (H:File b) (sc:Scalars P) (u:Input F P) (old a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat):Prop:=
  ∀ D V' M' n,Shield old H D→m≤n→Small b n→(∀t<m,V' t=V t ∧ M' t=M t)→
    Feed D sc u old a V' M' dec n

theorem Provider.push (p:Provider H sc u old a V M dec m)
    (f:Shield old H D) (le:m≤n) (ext:∀t<m,V' t=V t ∧ M' t=M t):
    Provider D sc u old a V' M' dec n:=by
  intro U X Y t g lt sm add
  apply p _ _ _ _ (f.trans g) (Nat.le_trans le lt) sm
  intro i l
  obtain ⟨a,b⟩:=add _ (Nat.lt_of_lt_of_le l le)
  exact ⟨a.trans (ext i l).1,b.trans (ext i l).2⟩

theorem provider (en:Enabled T sc u old) (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (src:∀i,role old i=.plus→Seen H sc u V M dec m i 1 (Raw.offset old i))
    (tr:Debit rd G a E bill)
    (focus:Focused sc u a V' M' dec n d) (cover:WordRoll.Covers dec (grand u))
    (book:Archive H.main old (capacityN u.n)) (layout:Layout H z old base d tag ctr)
    (track:tracks H.main 0 (capacityN u.n) (number a.line.desk)) (model:Model H.main (capacityN u.n) a.line.desk)
    (up:m≤n) (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (c:Small b 66) (space:Small b (capacityN u.n)):
    Provider H sc u old a V' M' dec n:=by
  intro D X Y l frame le sm add
  have bound:=(Packed.high en.legal en.reached).2
  have keep:∀t<m,X t=V t ∧ Y t=M t:=by
    intro t lt
    obtain ⟨a,b⟩:=add t (by omega)
    exact ⟨a.trans (ext t lt).1,b.trans (ext t lt).2⟩
  obtain ⟨arch,ly⟩:=preserved en space c frame book layout
  have updated:Focused sc u a X Y dec l d:=by
    refine ⟨Nat.lt_of_lt_of_le focus.live le,?_⟩
    rw [(add d focus.live).1,(add d focus.live).2]
    exact focus.value
  have originRead (ρ:Env b) (cs:Const ρ):Reads D.main ρ origin d:=by
    have t:=rowRead (H:=D) cs (slot:=1) (i:=0) (by decide) .zero
    rw [ly.focus] at t;exact t
  refine ⟨?_,arch,?_,?_⟩
  · intro i lt
    have s (j:Nat)(hj:j≤15):get D.main .gram 8 j i=get H.main .gram 8 j i:=
      frame.kept _ (c.down (by decide)) _ (c.down (by omega)) _ (space.down (by omega)) (by omega)
    rw [s 0 (by decide),s 15 (by decide)]
    obtain ⟨q,ps,h⟩:=model
    refine ⟨track i lt,fun mi=>?_⟩
    have v:=(ps i lt).1;rw [h i mi] at v;exact v
  · intro x mem sl ρ cs ix
    have mi:=(Raw.Birth.source a₀ st tr mem).1
    obtain ⟨a,b⟩:=idlePair en a₀ st bank record cover (sm.down (by omega)) mi sl arch ly cs ix
    exact ⟨_,_,d,a,b,originRead _ cs,idle en a₀ st bank record bound tr mem sl updated cover
      (by omega) keep⟩
  intro x mem awake ρ cs ix
  obtain ⟨v,g,k,p,label,ready⟩:=engaged a₀ st record src tr mem awake updated cover (by omega) keep
  obtain ⟨a,b,s⟩:=busyPair st tr mem awake p ((frame.plus _ p.src).trans label) bound space sm ready arch ly cs ix
  exact ⟨_,_,_,_,a,b,s,originRead _ cs,ready⟩

#print axioms provider
end Rise
end Account
end Bias
end WordRAM.Native
