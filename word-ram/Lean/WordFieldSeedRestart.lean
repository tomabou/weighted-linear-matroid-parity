import WordFieldSeedLoop
import WordHighSender
import WordBiasBounds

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

namespace Seeds
open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono (Present)
open Low32.Chrono.Tint (Model)
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open PortBill (physical)
open Reentry (ReadyFile)
variable {N p price:Nat} {front tail:List Code}

open Low32.Salary.Gather (desc)
open WordRoll.Buckets (shiftStart shiftEnd cuts)
open Low32.Salary.Carry (remaining lengths)
open WordAudit (blockWidth blockCount)
open Reentry (Restarted)
variable {c:Cursor sc u} {cold:Nat}

theorem funded (legal:u.Legal) (weights:W≤(u.n+2)^d) (mem:Small cold 5000):
    let w:=blockWidth (grand u)
    let K:=WordRenewRoom.cap u W
    Room (WordGlobalWidth.bits cold d u.n) w K (blockCount (grand u)) (2000*grand u+10)
      (4000000*(grand u*w)) ∧ 2*maxPrice u W≤K:=by
  obtain ⟨_,full,split,big⟩:=Origin.roomAt legal weights mem
  refine ⟨⟨full,split,?_,?_⟩,big⟩
  · apply (WordGlobalWidth.address (d:=d) (n:=u.n) (j:=1) mem (by decide)).down
    rw [Nat.pow_one]
    have h:=legal.2.1
    unfold grand ParityPriceDigits.count
    unfold Input.n at h ⊢
    omega
  intro j bound
  exact (Origin.tariff _ _ (by have:=legal.1;unfold grand;omega) (by omega)).2

theorem cost (c:Cursor sc u) :
    Reentry.size c + 2*(Raw.plus (after c)).length≤32*grand u+2:=by
  obtain ⟨ok,_,_,act⟩:=(cycle c).2.2.2.2
  have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
  have le : cuts (contactAt c).x.harvest≤remaining (contactAt c).x.harvest u:=by
    unfold cuts remaining;omega
  have len:(Raw.plus (after c)).length≤(axes (after c)).length:=List.length_filter_le _ _
  have v:=lengths c
  unfold Reentry.size shiftEnd shiftStart
  omega

theorem fromRestart (front tail:List Code) (pc:Small b (front.length+47))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:2*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M)
    (p:Present H.main (physical u.n) (axes (after c)))
    (model:Model H.main (physical u.n) (after c).line.desk):
    let l:=Reentry.size c+2*(Raw.plus (after c)).length
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+48))) q ∧
      q≤14+170*physical u.n+(Raw.plus (after c)).length*price ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧
      Ledger D sc u (after c) V' M' (desc w (grand u)) l [] ∧
      (∀t<Reentry.size c,V' t=V t ∧ M' t=M t) ∧ Kept H D:=by
  have en:=e.reenter busy
  have ok:=en.reached.authorized.1
  have cov:WordRoll.Covers (desc w (grand u)) (grand u):=by
    intro z i eq
    unfold desc at eq
    split at eq
    · simp only [Option.some.injEq] at eq;omega
    contradiction
  apply loadFrom front tail pc en input cov big nreg room s.env s.reset.store
  · refine ⟨tag p model,?_⟩
    intro x
    have live:=ok.state.mounted.st.armed.ready.live.live x.property
    exact ⟨_,_,s.dir.row x.val live,s.pin,Reentry.sender x e s⟩
  · intro k mk
    have live:=(tipIdle ok mk).1
    exact ⟨_,s.dir.row _ live,s.prices _ live⟩
  · have:=cost c;omega

#print axioms funded
#print axioms fromRestart
end Seeds
end Account
end Bias
end WordRAM.Native
