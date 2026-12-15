import WordSpotWeave
import WordSpotOnline


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

/-- All signed price and alias banks are untouched during this pass. -/
structure Inscribed (σ τ:State b f) (D N p:Nat) (x:Sheet F P)
    (name:Nat→Nat) (t:Slots):Prop where
  out:Output (index σ) t D N p (population x) name
  here:∀i,Small b i→index τ i=t i
  data:τ.data=σ.data
  answer:τ.out=σ.out

theorem Inscribed.same (r:Inscribed σ τ D N p x name t)
    (i:Nat) (si:Small b i) (ok:safe D N i):index τ i=index σ i:=
  (r.here _ si).trans (r.out.keep i ok)

theorem inscribe (L:Lines b pc (emit bothCode pc) prog) (pos:σ.pc.val=pc)
    (e:Input (index σ) D N p (population x) name)
    (small:Small b 45) (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+doubleFee N)):
    ∃τ j t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤doubleFee N ∧
      τ.pc.val=pc+width bothCode ∧ Inscribed σ τ D N p x name t ∧ Arena.Low τ (n+j):=by
  have lim:peak bothCode≤45:=by decide
  obtain ⟨t,r,s⟩:=double e
  obtain ⟨τ,j,run,le,last,words,data,out⟩:=realize (C:=C) (I:=I) (H:=H) r L
    (small.down lim) pos (capped lo) room
  exact ⟨τ,j,t,run,le,last,⟨s,words,data,out⟩,LowNext lit lo run⟩

theorem readyBack (base:Deck.Given γ B D N x.line name)
    (old:Deck.Result γ δ D N p x.line name)
    (low:49≤D) (stock:Stock δ σ D N p x name)
    (w:Inscribed σ τ D N p x name t):Deck.Back.Ready τ γ D N:=by
  have cap:=base.extent
  have pos:=stock.input.pos
  have keep (i:Nat) (z:D+11*N≤i) (d:i<D+14*N ∨ D+59*N≤i ∧ i<D+60*N):
      index τ i=index δ i:=by
    have ok:safe D N i:=by
      refine ⟨by omega,?_,by omega⟩
      intros;omega
    exact (w.same _ (cap.down (by omega)) ok).trans
      (stock.words _ (cap.down (by omega)) (by unfold bank;omega))
  exact Deck.Back.launch base old
    ((w.here _ (cap.down (by omega))).trans w.out.layout.header)
    ((w.here _ (cap.down (by omega))).trans w.out.layout.num)
    ((w.here _ (cap.down (by omega))).trans w.out.layout.backup)
    (fun i h=>keep _ (by unfold address;omega) (by unfold address;omega))
    (fun i h=>keep _ (by unfold address;omega) (by unfold address;omega))
    (fun i h=>keep _ (by omega) (by omega))

structure BeforeProbe (σ τ:State b f) (D N p:Nat) (x:Sheet F P)
    (name:Nat→Nat) (t:Slots):Prop where
  streams:Output (index σ) t D N p (population x) name
  slots:∀i,Small b i→(28≤i ∧ i<D+11*N ∨ D+14*N≤i)→index τ i=t i
  hits:Receipts τ D N p x name

theorem beforeProbe (initial:Origin δ D N p g tab x name)
    (stock:Stock δ σ D N p x name)
    (w:Inscribed σ τ D N p x name t)
    (v:Deck.Back.Settled τ υ γ D N N) {β:State b f} (q:Copied υ β undo):
    BeforeProbe σ β D N p x name t:=by
  have sm:=initial.small
  have lo:=initial.lowest
  have pos:=initial.pos
  have eq (i) (si:Small b i) (k:28≤i ∧ i<D+11*N ∨ D+14*N≤i):index β i=t i:=
    (q.keep i si (by simp [undo];omega)).trans
      ((v.same _ si (by unfold Deck.away;omega) (by omega)).trans (w.here _ si))
  refine ⟨w.out,eq,stock.hits.move initial.card.size (by omega) ?_⟩
  intro i l m
  exact (eq i (sm.down (by omega)) (by omega)).trans (w.out.keep i
    ⟨by omega,by intros;omega,by omega⟩)

#print axioms beforeProbe
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

def reserved (D N i:Nat):Prop:=
  i<7 ∨ i=9 ∨ (46≤i ∧ i<D+11*N) ∨ (D+14*N≤i ∧ i<D+42*N) ∨
    (D+48*N≤i ∧ i<D+53*N) ∨ (D+60*N≤i ∧ i<D+80*N) ∨ D+116*N≤i

structure Settled (γ τ:State b f) (D N:Nat):Prop where
  words:∀i,Small b i→ reserved D N i→index τ i=index γ i
  headers:∀i<N,∀z≤2,index τ (address D N i+z)=index γ (address D N i+z)
  pointers:∀i<N,index τ (D+57*N+2*i)=address D N i
  data:τ.data=γ.data
  out:τ.out=γ.out

theorem settle (initial:Origin δ D N p g tab x name)
    (old:Deck.Result γ δ D N p x.line name)
    (stock:Stock δ σ D N p x name)
    (w:Inscribed σ τ D N p x name t)
    (v:Deck.Back.Settled τ υ γ D N N) {β:State b f} (q:Copied υ β undo):
    Settled γ β D N:=by
  have sm:=initial.small
  have lo:=initial.lowest
  have pos:=initial.pos
  have keep(i) (si:Small b i) (bi:bank D N i) (ok:safe D N i):index τ i=index δ i:=
    (w.same i si ok).trans (stock.words i si bi)
  have eq(i) (si:Small b i) (hi:i≤2 ∨ 46≤i) (gap:i<D+11*N ∨ D+14*N≤i):
      index β i=index τ i:=
    (q.keep i si (by simp [undo];omega)).trans (v.same _ si (by unfold Deck.away;omega) (by omega))
  have saved:Parked δ υ:=by
    apply stock.park.move
    intro i l h
    rw [v.same _ (sm.down (by omega)) (by unfold Deck.away;omega) (by omega)]
    exact w.same i (sm.down (by omega)) ⟨by omega,by intros;omega,by omega⟩
  refine ⟨?_,?_,?_,q.data.trans (v.data.trans
    (w.data.trans (stock.data.trans old.data))),q.out.trans (v.output.trans
    (w.answer.trans (stock.out.trans old.output)))⟩
  · intro i si ri
    unfold reserved at ri
    have clr:Deck.Clear D N i:=by unfold Deck.Clear Deck.away;omega
    rw [←old.same _ si clr]
    by_cases j:i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=9
    · exact saved.restore q (sm.down (by omega)) j
    rw [eq i si (by omega) (by omega)]
    exact keep i si (by unfold bank;omega) ⟨by omega,by intros;omega,by omega⟩
  · intro i l z hi
    rw [q.keep _ (sm.down (by unfold address;omega)) (by simp [undo,address];omega)]
    rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl
    · rw [Nat.add_zero,v.heads _ l]
      exact (keep _ (sm.down (by unfold address;omega)) (by unfold address bank;omega)
        ⟨by unfold address;omega,by unfold address;intros;omega,by unfold address;omega⟩).trans
        (old.heads _ l)
    · exact v.side _ l
    exact v.id _ l
  intro i h
  have si:Small b (D+57*N+2*i):=sm.down (by omega)
  rw [eq _ si (by omega) (by omega),keep _ si (by unfold bank;omega)
    ⟨by omega,by intros;omega,by omega⟩]
  exact (old.slots _ h).1

def debit (N:Nat):=doubleFee N+(3+10*N)+6
def backPc (pc:Nat):=pc+width bothCode
def undoPc (pc:Nat):=backPc pc+12
def exitPc (pc:Nat):=undoPc pc+width (relay undo)

structure WriteAt (b pc:Nat) (prog:List Code):Prop where
  write:Lines b pc (emit bothCode pc) prog
  back:Lines b (backPc pc) (Deck.Back.code (backPc pc)) prog
  undoHere:Lines b (undoPc pc) (emit (relay undo) (undoPc pc)) prog
  fit:Small b (undoPc pc)

theorem produce (site:WriteAt b pc prog)
    (initial:Origin δ D N p g tab x name)
    (base:Deck.Given γ B D N x.line name)
    (old:Deck.Result γ δ D N p x.line name)
    (stock:Stock δ σ D N p x name)
    (pos:σ.pc.val=pc) (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+debit N)):
    ∃β j t,Run C I prog ⟨σ,H⟩ (.step ⟨β,H⟩) j ∧ j≤debit N ∧
      β.pc.val=exitPc pc ∧ BeforeProbe σ β D N p x name t ∧ Settled γ β D N ∧
      Arena.Low β (n+j):=by
  have l:=initial.lowest
  have sm:=initial.small
  unfold debit at room
  obtain ⟨τ,k,t,e,le,here,w,now⟩:=inscribe (C:=C) (I:=I) (H:=H) site.write pos stock.input
    (sm.down (by omega)) lo lit (room.down (by omega))
  obtain ⟨υ,m,r,cap,v,_⟩:=Deck.Back.restore (C:=C) (I:=I) (H:=H) site.back (readyBack base old l stock w)
  have resetτ:Ordinary.go τ (backPc pc)=τ:=by
    have h:idx b (backPc pc)=τ.pc:=Fin.ext
      ((idx_eq (site.fit.down (by unfold undoPc;omega))).trans here.symm)
    simp [Ordinary.go,h]
  unfold WordBootAuxCPU.atPC at r
  rw [resetτ] at r
  have ep:peak (relay undo)≤36:=by decide
  have start:=e.append r
  obtain ⟨β,i,k',le',last,q,_⟩:=relayRun (C:=C) (I:=I) (H:=H) site.undoHere
    (show (Ordinary.go υ (undoPc pc)).pc.val=undoPc pc from idx_eq site.fit)
    (sm.down (by omega)) (LowNext lit lo start) (Nat.le_trans lit (by omega))
    (room.down (by change n+(k+m)+6≤_;omega))
  change i≤6 at le'
  have q₂:Copied υ β undo:=⟨q.words,q.data,q.out⟩
  have result:=start.append k'
  exact ⟨β,_,t,result,by unfold debit;omega,last,beforeProbe initial stock w v q₂,
    settle initial old stock w v q₂,LowNext lit lo result⟩

#print axioms produce
end WordAudit.Clock.Agenda.Send
