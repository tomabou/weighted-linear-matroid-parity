import WordFieldBirthSponsor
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

/-- Frame preserving every old sender handle, including active→inactive
transitions which later raw-price re-registration may consume. -/
structure Shield (old:Sheet F P) (H D:File b):Prop where
  kept:Kept H D
  plus:∀i,role old i=.plus→get D.main .gram 13 (i+1) 1=get H.main .gram 13 (i+1) 1

theorem Shield.refl (old:Sheet F P) (H:File b):Shield old H H:=
  ⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Shield.trans (p:Shield old H D) (q:Shield old D U):Shield old H U:=
  ⟨p.kept.trans q.kept,fun i hi=>(q.plus i hi).trans (p.plus i hi)⟩
theorem Shield.write (en:Enabled T sc u old)
    (size:Small b (capacityN u.n)) (c:Small b 66) (p:Patched H D i m)
    (off:role old i≠.plus):Shield old H D:=by
  refine ⟨Kept.patched p,?_⟩
  intro j hj
  have eq:=Packed.high en.legal en.reached
  have live:=en.reached.authorized.1.state.mounted.st.armed.ready.live.live hj
  have ne:i≠j:=by intro e;subst j;contradiction
  exact p.other _ (c.down (by decide)) _ (size.down (eq.2 _ live)) _ (c.down (by decide)) (by omega)

theorem preserved (en:Enabled T sc u old) (size:Small b (capacityN u.n)) (c:Small b 66)
    (p:Shield old H D) (bk:Archive H.main old (capacityN u.n)) (lay:Layout H z old base d tag ctr):
    Archive D.main old (capacityN u.n) ∧ Layout D z old base d tag ctr:=by
  have small (i:Nat) (mi:i∈axes old):Small b (i+1):=size.down ((Packed.high en.legal en.reached).2 _ mi)
  have f (j:Nat) (l:j≤18) (i:Nat) (mi:i∈axes old):get D.main .gram 28 j i=get H.main .gram 28 j i:=
    p.kept _ (c.down (by decide)) _ (c.down (by omega)) _ ((small _ mi).down (by omega)) (by omega)
  refine ⟨⟨fun _ mi=>(f 15 (by decide) _ mi).trans (bk.plus _ mi),
    fun _ mi=>(f 16 (by decide) _ mi).trans (bk.idle _ mi),
    fun _ mi=>(f 18 (by decide) _ mi).trans (bk.mark _ mi),
    fun _ mi _ pos same=>(f 4 (by decide) _ mi).trans (bk.prev _ mi _ pos same)⟩,
    (p.kept _ (c.down (by decide)) 0 small_zero 3 (c.down (by decide)) (by decide)).trans lay.anchor,
    (p.kept _ (c.down (by decide)) 0 small_zero 1 (c.down (by decide)) (by decide)).trans lay.focus,
    fun _ mi sl=>(p.kept _ (c.down (by decide)) _ (small _ mi) 0 small_zero (by omega)).trans (lay.price _ mi sl),
    fun _ mi sl mk=>(p.kept _ (c.down (by decide)) _ (small _ mi) 3 (c.down (by decide)) (by omega)).trans
      (lay.paired _ mi sl mk),
    fun _ mi mk=>(p.kept _ (c.down (by decide)) _ (small _ mi) 4 (c.down (by decide)) (by omega)).trans
      (lay.tip _ mi mk)⟩

structure Feed (H:File b) (sc:Scalars P) (u:Input F P) (old a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat):Prop where
  roleTag:∀i<capacityN u.n,get H.main .gram 8 0 i=number a.line.desk i ∧
    (i∈axes a → get H.main .gram 8 15 i=bit (decide (role a i=.plus)))
  oldTag:Archive H.main old (capacityN u.n)
  first:∀x:a.line.desk.s.Sender,x.val∈Raw.birth old a→ role old x.val=.idle→
    ∀ρ,Const ρ→atReg ρ .old (x.val+1:Nat)→
    ∃i j d:Nat,Reads H.main ρ aIdle i ∧ Reads H.main ρ bIdle j ∧ Reads H.main ρ origin d ∧
      Supply sc u a x V M dec m i j d
  second:∀x:a.line.desk.s.Sender,x.val∈Raw.birth old a→ role old x.val≠.idle→
    ∀ρ,Const ρ→atReg ρ .old (x.val+1:Nat)→
    ∃i j k d:Nat,Reads H.main ρ aBusy i ∧ Reads H.main ρ bBusy j ∧ Reads H.main ρ cBusy k ∧
      Reads H.main ρ origin d ∧ Rows sc u a x V M dec m i j k d

#print axioms preserved
end Rise
end Account
end Bias
end WordRAM.Native
