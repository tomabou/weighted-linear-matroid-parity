import WordFieldSeedJoint
import WordHighArchiveRun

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

def archived (pc:Nat) := Centers.program 19 pc ++ [.execute false Centers.archive] ++ block (pc+58)

theorem archived_length (pc:Nat):(archived pc).length=106:=by
  rw [archived,List.length_append,List.length_append,Centers.slots];rfl

theorem archivedAt (front tail:List Code) (pc:Small b (front.length+105))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M) (chart:Reentry.Chart (after c) H.main (physical u.n+1))
    (p:Present H.main (physical u.n) (axes (after c)))
    (model:Model H.main (physical u.n) (after c).line.desk):
    let l:=output c+2*(Raw.plus (after c)).length
    ∃D q V' M' L S,Run C I (front++archived front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+106))) q ∧
      q≤phaseFee c r w+(58+42*(physical u.n+1)+92*(after c).book.cs.length)+(14+170*physical u.n+(Raw.plus (after c)).length*price) ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧
      Ledger D sc u (after c) V' M' (desc w (grand u)) l [] ∧
      Intact V M (Reentry.size c) L S ∧ Intact L S (output c) V' M' ∧
      Catalog sc u (after c) L S (desc w (grand u)) (Reentry.source c) (Reentry.size c) (axes (after c)).length ∧
      Centers.Archived D.main (after c) (Reentry.size c+(after c).book.cs.length) (physical u.n+1) ∧
      (∀j,Small b j→∀t,Small b t→∀k,Small b k→
        j≠13 ∨ k=0 ∨ (t=0 ∧ k≤2) ∨ k>4 ∨ (t≠0 ∧ k=3)→
        get D.main .gram j t k=get H.main .gram j t k):=by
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
  obtain ⟨A,q,L,S,run,cost₁,t₀,cfg₀,same,ext,anchors⟩:=Centers.startup (C:=C) (I:=I) en input
    s chart big lim room.full (room.cap.down (by omega)) front ([.execute false Centers.archive]++block (front.length+58)++tail) 19 nreg
      (pc.down (by omega))
  let F₁:=front++Centers.program 19 front.length
  let F₂:=F₁++[Code.execute false Centers.archive]
  have len:F₁.length=front.length+57:=by unfold F₁;rw [List.length_append,Centers.slots]
  have len₂:F₂.length=front.length+58:=by unfold F₂;rw [List.length_append,len];rfl
  have at₁:=WordBootCell.embedded F₁ [Code.execute false Centers.archive] (block (front.length+58)++tail)
    0 (by decide)
  rw [Nat.add_zero,len] at at₁
  have idx:Low32.Flat.Index A.main (after c).book (axes (after c)) Low32.Ingest.dir (physical u.n+1):=by
    have f:Reentry.Chart (after c) A.main (physical u.n+1):=chart.copy (by
      intro p l h j k
      unfold get;rw [same])
    exact f.idx
  obtain ⟨B,e₀,write,cost₀,fr,pin,t,cfg,_,_⟩:=Centers.slotAt (C:=C) (I:=I) (σ:=σ)
    ok idx (Packed.renew c) t₀ cfg₀ (lim.down (by omega)) (pc.down (by omega)) at₁
  have lift:Reentry.size c≤output c:=by unfold output;omega
  have same₀ (j t k:Nat):get A.main .gram j t k=get H.main .gram j t k:=by unfold get;rw [same]
  have stays (t k:Nat) (st:Small b t) (sk:k≤1):get B.main .gram 13 t k=get H.main .gram 13 t k:=
    (fr.rows _ (cfg.const.space.down (by decide)) _ st _ (cfg.const.space.down (by omega))
      (by omega)).trans (same₀ _ _ _)
  have wide (i:Nat) (hi:i∈axes (after c)):Small b (i+1):=
    lim.down (by have:=(Packed.high en.legal en.reached).2 _ hi;omega)
  have ready:ReadyFile B (output c):=⟨cfg.dst,cfg.blk,cfg.dig,cfg.const⟩
  have feed:Feed B sc u (after c) L S (desc w (grand u)) (output c):=by
    refine ⟨?_,?_⟩
    · intro j l
      simp only [fr.matrix 8 (cfg.const.space.down (by decide)) (by decide),same₀]
      exact tag p model j l
    intro x
    have live:=ok.state.mounted.st.armed.ready.live.live x.property
    exact ⟨_,_,(stays _ _ (wide _ live) (by decide)).trans (s.dir.row x.val live),(stays 0 1 small_zero (by decide)).trans s.pin,
      grew (Reentry.sender x e s) ext lift⟩
  have tips:∀k∈(after c).book.cs,Seen B sc u L S (desc w (grand u)) (output c)
      (tip (after c).book k) 0 ((after c).book.p (tip (after c).book k)):=by
    intro k mk
    have live:=(tipIdle ok mk).1
    exact ⟨_,(stays _ _ (wide _ live) (by decide)).trans (s.dir.row _ live),ext.label lift (s.prices _ live)⟩
  obtain ⟨D,q',V',M',finish,cost₂,z,tab,log,new,kept⟩:=
    loadFrom (C:=C) (I:=I) F₂ tail
      (pc.down (by rw [len₂])) en input cov (by omega) nreg room ready t feed tips (by omega)
  rw [len₂] at finish
  simp only [archived,F₂,F₁,List.append_assoc] at finish write run ⊢
  refine ⟨D,_,V',M',L,S,(run.append write).append finish,
    Nat.add_le_add (Nat.add_le_add cost₁ cost₀) cost₂,z,tab,log,ext,new,anchors,⟨?_,?_⟩,?_⟩
  · exact (kept 13 (cfg.const.space.down (by decide)) 0 small_zero 3 (cfg.const.space.down (by decide))
      (by decide)).trans pin.anchor
  · intro i hi
    rw [kept 13 (cfg.const.space.down (by decide)) _ (lim.down (by omega)) 4
      (cfg.const.space.down (by decide)) (by omega)]
    exact pin.whereAt _ hi
  intro j sj t st k sk cond
  rw [kept _ sj _ st _ sk (by omega),fr.rows _ sj _ st _ sk (by omega),same₀]

#print axioms archivedAt
end Seeds
end Account
end Bias
end WordRAM.Native
