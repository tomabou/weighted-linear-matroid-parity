import WordGiftOpen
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

abbrev highRows (u : Input F P) := blockCount (grand u)
abbrev highWidth (u : Input F P) := blockWidth (grand u)
abbrev expanded (T : TensorBlocks.Table) (u : Input F P) (front : List Code) (n m : Nat):=
  ceiling T u front n m

theorem close (r : Open T C u sc s name S x X σ H n Q V M D m K)
    (pos : σ.pc.val=front.length)
    (pre : Start (visit T front back) u (pack x X front.length) n)
    (sp : Small b (ceiling T u front n m)) (head : Small b (header T+5))
    (weights : Ix b→Word b) :
    let fuel:=ceiling T u front n m
    ∃ (Y : Tape F) (B : File b) (j : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C u weights) (visit T front back) ⟨σ,H⟩
        (.step (state C B (pack x Y (before T front).length))) j ∧ j≤allowance u m ∧
      Start (visit T front back) u (pack x Y (before T front).length) fuel ∧
      Closed T sc u s Y B name Q V M m (highRows u) (highWidth u) K fuel ∧
      AtContact B sc u s D L₀ V M m (highRows u) (highWidth u) ∧
      Keeps H B ∧ Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) Y ∧
      Y.mem=X.mem ∧ ∀i,Small b i→26<i→Y.ix i=index σ i:=by
  intro fuel
  obtain ⟨τ,B,j,run,bill,pc,ix16,ix23,seen,fr,keep⟩:=entrance (back:=back) r pos sp head weights
  have bank:=r.bank.restore keep
  have old : n≤fuel:=by unfold fuel ceiling;omega
  have size : m≤fuel:=by unfold fuel ceiling allowance;omega
  have lim : (before T front).length≤fuel:=Nat.le_add_left ..
  have start : Start (visit T front back) u (pack x X (before T front).length) fuel :=
    ⟨⟨lim,fun i=>(pre.moves.2 i).trans old⟩,pre.prog.trans old,pre.rows.trans old,
      pre.pairs.trans old,pre.columns.trans old⟩
  have dir:=raiseDir (s:=s) (T:=T) (u:=u) r.dir old sp
  obtain ⟨ready,_,_,_,_,act⟩:=r.en.reached.authorized
  obtain ⟨top,model,small⟩:=r.model
  have names (i : Nat) (mi : i∈s.line.desk.shelf.axes) :=
    Nat.lt_of_lt_of_le (model.lt _ mi) small
  have dims:=WordAudit.sizes r.en.legal
  have len : s.line.desk.shelf.axes.length≤physical u.n:=by
    have sz : s.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
    omega
  have bounds:=WordOrbit.Packed.high r.en.legal r.en.reached
  have lo:=r.dir.lo
  have high:=r.dir.hi
  have hdr : OnHeader τ X (directory T u.n) (physical u.n):=by
    intro i l h
    exact (fr i (sp.down (by omega)) (by omega)).trans (r.headers _ l h)
  have cap : Small b (slot (directory T u.n) (physical u.n)+1):=by
    apply sp.down
    unfold Seal.slot ceiling allowance cacheCost;omega
  have gt : 26<slot (directory T u.n) (physical u.n):=by unfold Seal.slot;omega
  have first:=(fr _ (cap.down (Nat.le_add_right ..)) gt).trans r.pairs
  have last:=(fr _ cap (by omega)).trans r.count
  obtain ⟨eq,height,buf,d,arch⟩:=WordContactView.from_native seen pc start r.buffer dir names
    bounds.2 len hdr cap first last
  have low:=StencilQuiet.low T
  have dim:=r.buffer.live.dim
  have read (i : Nat) (si : Small b i) : (liftTape X τ).ix i=index τ i :=ite_eq_left si
  have sizeT:=head.down (show header T≤header T+5 by omega)
  have dimT : (liftTape X τ).ix (header T)=physical u.n:=by
    rw [read _ sizeT,seen.keep _ sizeT,dim]
    have:=r.buffer.live.rptr;have:=r.buffer.ptr
    unfold Arena.pinned;omega
  obtain ⟨sw,rs,cap₀,_⟩:=blockDims dims.1
  have smallR : Small b (2*blockCount (grand u)):=by
    apply sp.down;have:=Nat.sqrt_le_self (grand u)
    unfold blockWidth at rs;omega
  obtain ⟨owner,p⟩:=assemble r.en r.contact cap₀ bank.keys
  obtain ⟨L₀,contact⟩:=bank.prepare (sp.down size) smallR
  refine ⟨liftTape X τ,B,j,L₀,?_,bill,height,⟨ready,r.contact,d,names,dimT,arch,
    (read _ (head.down (by omega))).trans ix23,(read _ (head.down (by omega))).trans ix16,
    sw,cap₀,bank.store,r.en,.idle,_,_,p⟩,contact,keep,buf,rfl,fun i si hi=>(read i si).trans (fr i si hi)⟩
  unfold state;rw [eq];exact run

#print axioms close
end WordRAM.FieldCPU.Gift.Restore
