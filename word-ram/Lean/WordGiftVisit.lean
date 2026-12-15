import WordGiftClose
namespace WordRAM.FieldCPU.Gift.Restore
open Ordinary Native ParityCode Lean.Grind
open Native.Probe (index set set_index set_ok Lines)
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (save captureAt ownEnv sameEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f n i j k p t : Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H G L : File b}
  {prog : List Code}

open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open StencilRelink (Buffer)
open RollCode (Tape pack)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand)
open WordOrbit (Contact)
open WordOrbit.Address (axes)
open Native.Pane (Directory)
open Native.Low32
open Native.Low32.Salary
open Native.Low32.Salary.Gather (desc)
open Native.Consult.Roster (Common Slot Slots)
open WordRelative.Source (contactAt after)
open WordFredman (Cell)
open WordAudit.Foreign.Weave (emit recover cacheCost width OnHeader)
open Arena (Shown liftTape)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {s : Sheet F P}
  {V : Store} {M : Nat→Int} {Q : Slots} {m R w K W top : Nat}
  {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F} {name : Nat→Nat}
  {c : Cursor sc u} {D : Nat→Nat} {L₀ : Nat→Nat→Int}
  {front back : List Code} {weights : Ix b→Word b}

open WordAudit (blockWidth blockCount blockDims)
open WordAudit.Foreign.Weave (loadDims)
open Seal (slot)

open Native.Linear (RoomFor)
open WordSize (maxPrice)

theorem terminal (r : Open T C u sc s name S x X σ H n Q V M D m K)
    (pos : σ.pc.val=front.length) (blank : σ.out=[])
    (pre : Start (visit T front back) u (pack x X front.length) n)
    (sp : Small b (ceiling T u front n m+14400*(u.n*u.n)+35))
    (head : Small b (header T+5)) (weights : Ix b→Word b) (done : (s.reenter sc u).debt u=0) :
    ∃o j, Run C (env C u weights) (visit T front back) ⟨σ,H⟩ (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤allowance u m+22400*(u.n*u.n)+22 ∧ u.right (reveal o) :=by
  obtain ⟨_,_,a,_,run,le,h,closed,cash,_⟩:=close r pos pre (sp.down (by omega)) head weights
  have empty : x.result=[]:=List.map_eq_nil_iff.mp (r.shown.out.symm.trans blank)
  obtain ⟨o,j,fin,ans,pay,valid⟩:=terminalOrigin (front:=before T front) (back:=back)
    C weights closed cash empty h sp (head.down (by omega)) done
  exact ⟨o,_,run.append fin,ans,by omega,valid⟩

theorem backFrame {B : File b} (h : Charged c G B L₀ R w K) (p : Keeps H G) :
    Charged c H B L₀ R w K :=by
  exact ⟨h.prices,h.index,h.prev,h.labels,h.turns,h.roster,fun i hi l j=>by
    rw [h.history i hi,p.main],h.reg,h.dir,h.raw,h.address,h.source,h.align,h.slots⟩

theorem regenerate (r : Open T C u sc (contactAt c).x name S x X σ H n Q V M D m K)
    (pos : σ.pc.val=front.length)
    (pre : Start (visit T front back) u (pack x X front.length) n)
    (sp : Small b (ceiling T u front n m+8484*u.n+154))
    (head : Small b (header T+5)) (weights : Ix b→Word b) (busy : 0<(after c).debt u)
    (input : WordSize.Axis.Integers sc u W)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K)
    (safe : RoomFor b 3 1 K (highWidth u) 1 1) :
    let fuel:=ceiling T u front n m
    ∃(B : File b) (Y : Tape F) (i : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C u weights) (visit T front back) ⟨σ,H⟩
        (.step (state C B (pack x Y (exit T front).length))) i ∧
      i≤allowance u m+350000*(grand u*grand u*highWidth u) ∧
      Start (visit T front back) u (pack x Y (exit T front).length) (fuel+8484*u.n+154) ∧
      Charged c H B L₀ (highRows u) (highWidth u) K ∧
      Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) Y ∧
      Y.mem=X.mem ∧ (∀i,Small b i→26<i→Y.ix i=index σ i) ∧
      Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧ Y.ix 16=grand u ∧ Y.ix 23=Q.origin ∧
      Directory b fuel (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y :=by
  intro fuel
  obtain ⟨X₀,_,a,_,run,le,h,closed,cash,frame,buf,mem,ix⟩:=
    close r pos pre (sp.down (by omega)) head weights
  obtain ⟨B,Y,j,z,jle,start,full,fr,idx14,idx15,d,dim,arch⟩:=
    regenerateOrigin (front:=before T front) (back:=back) C weights closed cash h sp
      (head.down (by omega)) busy rfl rfl input room safe
  refine ⟨B,Y,_,_,run.append z,Nat.add_le_add le jle,start,backFrame full frame,
    Arena.preserve buf ?_ fr.mem,fr.mem.trans mem,?_,idx14,idx15,(fr.fixed 16 (by unfold Debt.clean;omega)).trans closed.sizeAt,
    (fr.fixed 23 (by unfold Debt.clean;omega)).trans closed.origin,d,dim,arch⟩
  · intro i pin
    have:=buf.live.rptr;have:=buf.ptr;have:=StencilQuiet.low T
    have co : Small b (header T+1):=head.down (by omega)
    have g:=r.buffer.ptr;have:=r.buffer.live.rptr;have:=WordAudit.sizes r.en.legal
    have edge : 27≤X₀.ix (header T+1):=by
      rw [ix _ co (by omega),r.shown.keep _ co (by unfold Arena.pinned;omega)]
      exact r.narrow
    exact fr.fixed i (by unfold Debt.clean;unfold Arena.pinned at pin;omega)
  intro i si hi
  exact (fr.fixed i (by unfold Debt.clean;omega)).trans (ix _ si hi)

#print axioms terminal
#print axioms regenerate
end WordRAM.FieldCPU.Gift.Restore
