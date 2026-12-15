import WordFieldSeedRestart
import WordHighStartup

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
open Reentry (Restarted)
open Centers (output Intact Catalog phaseFee)
variable {c:Cursor sc u} {cold:Nat}

def complete (pc:Nat) := Centers.program 19 pc ++ block (pc+57)

theorem length (pc:Nat):(complete pc).length=105:=by
  rw [complete,List.length_append,Centers.slots];rfl

theorem capacity (c:Cursor sc u) :
    output c + 2*(Raw.plus (after c)).length≤40*grand u+2:=by
  obtain ⟨ok,_,_,act⟩:=(cycle c).2.2.2.2
  have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
  have eq:=RoundState.countAxes ok.state.mounted.st ok.state.even
  change (axes (after c)).length=2*(grand u+(after c).book.cs.length) at eq
  have:=cost c
  unfold output;omega

theorem restartAt (front tail:List Code) (pc:Small b (front.length+104))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M) (chart:Reentry.Chart (after c) H.main (physical u.n+1))
    (p:Present H.main (physical u.n) (axes (after c)))
    (model:Model H.main (physical u.n) (after c).line.desk):
    let l:=output c+2*(Raw.plus (after c)).length
    ∃D q V' M' L S,Run C I (front++complete front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+105))) q ∧
      q≤phaseFee c r w+(14+170*physical u.n+(Raw.plus (after c)).length*price) ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧
      Ledger D sc u (after c) V' M' (desc w (grand u)) l [] ∧
      Intact V M (Reentry.size c) L S ∧ Intact L S (output c) V' M' ∧
      Catalog sc u (after c) L S (desc w (grand u)) (Reentry.source c) (Reentry.size c) (axes (after c)).length ∧
      Kept H D:=by
  have en:=e.reenter busy
  have ok:=en.reached.authorized.1
  have cov:WordRoll.Covers (desc w (grand u)) (grand u):=by
    intro z i eq
    unfold desc at eq
    split at eq
    · simp only [Option.some.injEq] at eq;omega
    contradiction
  have space:=capacity c
  have lim:Small b (2*(physical u.n+1)+2*(after c).book.cs.length):=by
    apply room.cap.down
    have h:=e.legal.2.1
    have eq:=RoundState.countAxes ok.state.mounted.st ok.state.even
    change (axes (after c)).length=2*(grand u+(after c).book.cs.length) at eq
    obtain ⟨_,_,_,_,_,act⟩:=en.reached.authorized
    have wd:=(ok.state.bounded act).2
    change (axes (after c)).length≤6*grand u at wd
    unfold grand ParityPriceDigits.count physical at *
    unfold Input.n at *
    omega
  obtain ⟨B,q,L,S,run,cost₁,t,cfg,same,ext,anchors⟩:=Centers.startup (C:=C) (I:=I) en input
    s chart big lim room.full (room.cap.down (by omega)) front (block (front.length+57)++tail) 19 nreg
      (pc.down (by omega))
  have lift:Reentry.size c≤output c:=by unfold output;omega
  have stays (j t k:Nat):get B.main .gram j t k=get H.main .gram j t k:=by unfold get;rw [same]
  have ready:ReadyFile B (output c):=⟨cfg.dst,cfg.blk,cfg.dig,cfg.const⟩
  have feed:Feed B sc u (after c) L S (desc w (grand u)) (output c):=by
    refine ⟨?_,?_⟩
    · intro j l
      rw [stays,stays]
      exact tag p model j l
    intro x
    have live:=ok.state.mounted.st.armed.ready.live.live x.property
    exact ⟨_,_,(stays _ _ _).trans (s.dir.row x.val live),(stays _ _ _).trans s.pin,
      grew (Reentry.sender x e s) ext lift⟩
  have tips:∀k∈(after c).book.cs,Seen B sc u L S (desc w (grand u)) (output c)
      (tip (after c).book k) 0 ((after c).book.p (tip (after c).book k)):=by
    intro k mk
    have live:=(tipIdle ok mk).1
    exact ⟨_,(stays _ _ _).trans (s.dir.row _ live),ext.label lift (s.prices _ live)⟩
  have len:(front++Centers.program 19 front.length).length=front.length+57:=by
    rw [List.length_append,Centers.slots]
  obtain ⟨D,q',V',M',finish,cost₂,z,tab,log,new,kept⟩:=
    loadFrom (C:=C) (I:=I) (front++Centers.program 19 front.length) tail
      (pc.down (by rw [len])) en input cov (by omega) nreg room ready t feed tips (by omega)
  rw [len] at finish
  simp only [complete,List.append_assoc] at finish run ⊢
  exact ⟨D,_,V',M',L,S,run.append finish,Nat.add_le_add cost₁ cost₂,z,tab,log,ext,new,anchors,
     fun _ sj _ st _ sk h=>(kept _ sj _ st _ sk h).trans (stays _ _ _)⟩

#print axioms restartAt
end Seeds
end Account
end Bias
end WordRAM.Native
