import WordFieldContactPivot
import PortChartGaugePolishContact

/-! Lower the actual finite-field normalization of the contact rack.
Every reused command is price-free: the two passes only read ordinary
gate cards, form masked field vectors, and dispatch numeric edits. -/
namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open PortChart (Atom instr block)
open PortGauge
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortChart.Exit (Harvest)
open PortGauge.Polish (Bundle)

set_option maxRecDepth 9000
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

theorem blockClean (xs : List Atom) (h : ∀x∈xs,Address.price (instr x)=false) :
    Clean (block xs) := by
  induction xs with
  | nil => exact Clean.skip
  | cons x xs ih =>
    exact Clean.seq (fun _=>clean.one (h x List.mem_cons_self)) (ih (fun _ m=>h _ (.tail _ m)))

theorem equalClean (i j : Nat) {a b : PortChart.Cmd} (c : Clean a) (d : Clean b) :
    Clean (PortChart.equal i j a b) := Clean.fork (fun _=>rfl) (Clean.fork (fun _=>rfl) c d) d

theorem manyClean (d k : Nat) : Clean (PortChart.Replay.many d k) := by
  apply blockClean
  intro x m
  simp only [List.mem_replicate] at m
  rcases m with ⟨_,rfl⟩
  rfl

theorem hopClean (d s k : Nat) : Clean (PortChart.Replay.hop d s k) := by
  unfold PortChart.Replay.hop
  apply Clean.seq (blockClean _ (by simp [instr,Address.price]))
    (Clean.loop (fun _=>rfl) (Clean.seq (manyClean d k) (blockClean _ (by simp [instr,Address.price]))))

theorem steerClean (t : TensorBlocks.Table) : Clean (Deck.steer t) := by
  unfold Deck.steer
  exact Clean.seq (Clean.seq (blockClean _ (by simp [instr,Address.price])) (hopClean 40 1 12))
    (blockClean _ (by simp [Deck.stepOps,instr,Address.price]))

theorem takeClean (i j : Nat) : Clean (Reroll.takeWord i j) := by
  exact Clean.seq (manyClean 35 i) (blockClean _ (by simp [instr,Address.price]))

theorem writeClean (r s : Nat) : Clean (Form.write r s) :=
  Clean.seq (blockClean _ (by simp [instr,Address.price])) (manyClean 27 s)

theorem startClean (t : TensorBlocks.Table) (o : Nat) : Clean (Polish.beginAt t o) := by
  have seek : Clean (Reroll.seek t) :=
    Clean.seq (blockClean _ (by simp [instr,Address.price])) (hopClean 35 1 44)
  have anchor : Clean (Form.anchor t) := by
    unfold Form.anchor
    exact Clean.seq (blockClean _ (by simp [instr,Address.price]))
      (Clean.seq (hopClean 27 1 12) (Clean.seq (writeClean 26 1) (writeClean 18 1)))
  exact Clean.seq (Clean.seq (Clean.seq seek (takeClean o 26)) (takeClean 1 18)) (Clean.seq anchor (steerClean t))

theorem pullClean (d : Nat) : Clean (Deck.pull d) := blockClean _ (by simp [instr,Address.price])

theorem fieldsClean : Clean Deck.fields := by
  have f : Clean Deck.fill := blockClean _ (by simp [instr,Address.price])
  unfold Deck.fields
  exact Clean.seq (pullClean 24) (Clean.seq (pullClean 25) (Clean.seq (pullClean 28)
    (Clean.seq (pullClean 37) (Clean.seq (pullClean 30) (Clean.seq (pullClean 36) (Clean.seq (pullClean 27) f))))))

theorem chooseClean : Clean Polish.choose :=
  Clean.fork (fun _=>rfl) (blockClean _ (by simp [Polish.pick,instr,Address.price]))
    (blockClean _ (by simp [Polish.pick,instr,Address.price]))

theorem copyClean : Clean Deck.copy := by
  have b (j : Nat) : Clean (Deck.bit j) := blockClean _ (by simp [instr,Address.price])
  have select : Clean Deck.xor := equalClean _ _ (b _) (b _)
  have read : Clean Deck.fetch := blockClean _ (by simp [instr,Address.price])
  have send : Clean Deck.output := blockClean _ (by simp [instr,Address.price])
  exact Clean.loop (fun _=>rfl) (Clean.seq (Clean.seq read select) send)

theorem prepareClean (col : Bool) : Clean (Polish.prepare col) := by
  have halt : Clean (Polish.disable col) :=
    Clean.seq (Clean.seq (blockClean _ (by simp [instr,Address.price])) (hopClean 33 (Polish.index col) 1))
      (blockClean _ (by simp [Polish.sealBit,instr,Address.price]))
  exact Clean.seq (Clean.seq (Clean.seq fieldsClean chooseClean) copyClean) halt

theorem halfClean {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (col : Bool) :
    Clean (Polish.half a col) :=
  Clean.seq (Clean.seq (prepareClean col) (ContactPivot.cmd_clean a)) (steerClean a.tab)

theorem polishClean {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : Clean (Polish.command a) := by
  have pair : Clean (Polish.pair a) := Clean.seq (halfClean a false) (halfClean a true)
  have fwd : Clean (Polish.fwd a) :=
    Clean.loop (fun _=>rfl) (Clean.seq pair (blockClean _ (by simp [PortTwin.inc,instr,Address.price])))
  have revs : Clean (Polish.revs a) :=
    Clean.loop (fun _=>rfl) (Clean.seq (blockClean _ (by simp [Polish.decrease,instr,Address.price])) pair)
  exact Clean.seq (Clean.seq (startClean _ _) fwd) (Clean.seq (startClean _ _) revs)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {b f l n M A B J ret : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {h : Harvest F P}

theorem polishNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (ok : h.Contact sc u) (cards : Bundle a.tab u M A B J x h.board.oldGates h.board.newGates)
    (live : Live a.tab u S x) (fresh : FiveStore.eval S=Polish.freshMatrix h)
    (start : Start (code (Polish.command a) front ret back) u (jump x front.length) n)
    (retOk : ret≤n)
    (room : ∀j, j*width u.n≤FiveStore.width S+2*(h.board.old.length+2*h.board.new.length) →
      Small b (n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j)) :
    ∃ y S' j k,Run C ⟨image b C u,weights⟩ (code (Polish.command a) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) k ∧
      k≤Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j+1 ∧ FiveStore.eval S'=h.board.table ∧
      j*width u.n+FiveStore.width S'≤FiveStore.width S+2*(h.board.old.length+2*h.board.new.length) ∧
      Polish.Fence a.tab u M A x y ∧ Live a.tab u S' y ∧
      Start (code (Polish.command a) front ret back) u (jump y ret)
        (n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j) := by
  obtain ⟨y,S',j,op,table,pay,frame,new⟩:=Polish.cleanRun a ok cards live fresh
  obtain ⟨k,fee,state,run⟩:=ChartNative.run C H weights front back ret (Polish.command a)
    (polishClean a) op start (room j (by omega))
  refine ⟨y,S',j,k+1,run,by omega,table,pay,frame,new,?_⟩
  have grow (v : Nat) (v0 : v≤n+k) : v≤n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j := by omega
  exact ⟨⟨by change ret≤_;omega,fun i=>grow _ (state.moves.2 i)⟩,
    grow _ state.prog,grow _ state.rows,grow _ state.pairs,grow _ state.columns⟩

#print axioms polishNative
end WordRAM.FieldCPU.ContactPolish
