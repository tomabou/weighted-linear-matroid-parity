import WordGiftPads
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

def entryCode (T : TensorBlocks.Table) (p : Nat) :=
  emit (recover (header T)) p++seek (p+width (recover (header T)))
def before (T : TensorBlocks.Table) (front : List Code) :=
  front++entryCode T front.length
def visit (T : TensorBlocks.Table) (front back : List Code) :=
  trusted T (before T front) back
def exit (T : TensorBlocks.Table) (front : List Code) := exitAt T (before T front)
def allowance (u : Input F P) (m : Nat) := cacheCost (physical u.n)+18*m+20
def ceiling (T : TensorBlocks.Table) (u : Input F P) (front : List Code) (n m : Nat) :=
  n+allowance u m+(before T front).length

theorem prefixVisit (T : TensorBlocks.Table) (front back : List Code) :
    ∃tail,visit T front back=front++tail:=by
  obtain ⟨tail,h⟩:=trustedPrefix T (before T front) back
  exact ⟨_,h.trans (List.append_assoc ..)⟩
theorem visitEq (T : TensorBlocks.Table) (front back : List Code) :
    visit T front back=exit T front++back:=trustedEq _ _ _
theorem beforeLen (T : TensorBlocks.Table) (front : List Code) :
    (before T front).length=front.length+width (recover (header T))+8:=by
  rw [before,List.length_append,entryCode,List.length_append,WordAudit.Foreign.Weave.span]
  exact (Nat.add_assoc ..).symm

structure Open (T : TensorBlocks.Table) (C : Codec F f) (u : Input F P) (sc : Scalars P)
    (s : Sheet F P) (name : Nat→Nat) (S : FiveStore.Store F) (x : Ctrl F P) (X : Tape F)
    (σ : State b f) (H : File b) (n : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D : Nat→Nat) (m K : Nat) : Prop where
  en : Enabled T sc u s
  contact : Contact s
  shown : Shown C x T (physical u.n) (directory T u.n) X σ n
  buffer : Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X
  dir : Directory b n (directory T u.n) (physical u.n) X s.line name
  headers : OnHeader σ X (directory T u.n) (physical u.n)
  model : ∃top,WordField.Model s.line name top S ∧ top≤physical u.n
  pairs : index σ (slot (directory T u.n) (physical u.n))=u.g
  count : index σ (slot (directory T u.n) (physical u.n)+1)=ParityPriceDigits.count u
  narrow : 27≤X.ix (header T+1)
  bank : Pads H sc u s V M m (blockCount (grand u)) (blockWidth (grand u)) K Q D

theorem raiseDir {t : Nat} (dir : Directory b n (directory T u.n) (physical u.n) X s.line name)
    (le : n≤t) (room : Small b t) :
    Directory b t (directory T u.n) (physical u.n) X s.line name:=by
  refine ⟨dir.lo,Nat.le_trans dir.hi le,room,?_,dir.absent,dir.ptr,dir.list⟩
  intro i mi
  have p:=dir.hdr i mi
  exact ⟨p.base,p.endAt.trans le,p.cap,p.block,p.row,p.label,p.limit.trans le⟩

theorem entrance (r : Open T C u sc s name S x X σ H n Q V M D m K)
    (pos : σ.pc.val=front.length) (sp : Small b (ceiling T u front n m))
    (head : Small b (header T+5)) (weights : Ix b→Word b) :
    ∃ (τ : State b f) (B : File b) (j : Nat),
      Run C (env C u weights) (visit T front back) ⟨σ,H⟩ (.step ⟨τ,B⟩) j ∧ j≤allowance u m ∧
      τ.pc.val=(before T front).length ∧ index τ 16=grand u ∧ index τ 23=Q.origin ∧
      Shown C x T (physical u.n) (directory T u.n) X τ (ceiling T u front n m) ∧
      (∀i,Small b i→26<i→index τ i=index σ i) ∧ Keeps H B:=by
  have here : Lines b front.length (entryCode T front.length) (visit T front back):=by
    obtain ⟨tail,h⟩:=trustedPrefix T (before T front) back
    rw [visit,h]
    refine ⟨?_,WordBootCell.embedded front _ tail⟩
    rw [←List.length_append];exact sp.down (Nat.le_add_left ..)
  unfold entryCode at here
  obtain ⟨a,d⟩:=WordAudit.Foreign.Notify.segments here
  rw [WordAudit.Foreign.Weave.span] at d
  have lim : n+cacheCost (physical u.n)≤ceiling T u front n m:=by unfold ceiling allowance;omega
  have size : m≤ceiling T u front n m:=by unfold ceiling allowance;omega
  obtain ⟨υ,t,run,le,pc,dim,_,_,v,h⟩:=loadDims (I:=env C u weights) (H:=H) r.shown r.buffer
    r.en.legal r.en.even r.pairs r.count r.narrow a pos (sp.down lim) head
  have lo:=StencilQuiet.low T
  have label:=r.bank.keys.orig.live
  obtain ⟨A,τ,z,e,w,addr,cur⟩:=seekRun (C:=C) (I:=env C u weights) d (head.down (by omega))
    (sp.down (by omega)) r.bank.saved pc
  have same (i : Nat) (si : Small b i) (hi : 26<i) :=
    (w.same i si (by omega)).trans (h i si (by omega) (by omega) (by omega) (by omega))
  refine ⟨τ,A,_,run.append z,by unfold allowance;omega,by rw [beforeLen];exact cur,
    (w.same 16 (head.down (by omega)) (by decide)).trans dim,addr,
    ⟨?_,w.data.trans v.data,w.out.trans v.out,?_⟩,same,e⟩
  · intro i si pin
    have:=r.narrow
    exact (w.same i si (by unfold Arena.pinned at pin;omega)).trans (v.keep _ si pin)
  intro i si
  by_cases sameIdx : i=23
  · rw [sameIdx,addr];omega
  rw [w.same i si sameIdx];exact (v.low i si).trans lim

#print axioms entrance
end WordRAM.FieldCPU.Gift.Restore
