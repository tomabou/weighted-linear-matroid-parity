import WordFieldContactWindow
import PortBitmapCompact
import BitmapOrder

/-! Read the actual field-side indicators, compact them into the
solver's two active streams, and consume those streams immediately in
the fixed native support solver. -/
namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open RollCode (Tape pack)
open FiveStore (eval)
open StencilPivotCursor (key)
open StencilPort (header)
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

def afterBitmap (t : TensorBlocks.Table) (front : List Code) :=
  link front (PortBitmapCompact.cmd t) (front.length+StencilCode.size (PortBitmapCompact.cmd t)+1) []

theorem bitmapLength (t : TensorBlocks.Table) (front : List Code) :
    (afterBitmap t front).length=front.length+StencilCode.size (PortBitmapCompact.cmd t)+1 := by
  simp [afterBitmap,link,place,StencilCode.length,Nat.add_assoc]

def bitmapImage (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :=
  image t (afterBitmap t front) back ret

theorem bitmapImageSplit (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :
    ∃ tail,bitmapImage t front back ret=link front (PortBitmapCompact.cmd t) (afterBitmap t front).length tail := by
  unfold bitmapImage image
  refine ⟨(PortPeelLead.code t (afterBitmap t front).length).map Code.ordinary++[.ordinary (.jump ret)]++back,?_⟩
  simp [afterBitmap,link,place,StencilCode.length,Nat.add_assoc,List.append_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {b f n N w D ptr ret r : Nat} {ctrl : Ctrl F P}
  {X : Tape F} {S : FiveStore.Store F} {R K : List Nat} {mate : Nat→Nat}

theorem bitmapNative (sc : Scalars P) (t : TensorBlocks.Table) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (buffer : StencilRelink.Buffer t S N w D X) (square : N≤64*w*w)
    (count : X.ix (StencilPivotCursor.key D N+3)=r) (rN : r≤N) (ptrAt : ptr=StencilPivotCursor.key D N+8+r)
    (area : ptr+2*N≤X.ix (header t+1)) (flags : PortBitmap.Marked N ptr R K X)
    (slots : 5*R.length+1≤2*N) (nd : (R++K).Nodup)
    (unique : ParityNonzero.Only (eval S) R K mate) (bounded : ∀i∈R++K,i<N)
    (pre : Start (bitmapImage t front back ret) u (pack ctrl X front.length) n)
    (returns : ret≤n) (next : (afterBitmap t front).length≤n)
    (room : Small b (n+PortBitmapCompact.fee N+PortPeelLead.fee t N w R.length)) :
    ∃ Y xs steps,Run C ⟨Ordinary.image b C u,weights⟩ (bitmapImage t front back ret)
        (state C H (pack ctrl X front.length)) (.step (state C H (pack ctrl Y ret))) steps ∧
      steps≤PortBitmapCompact.fee N+PortPeelLead.fee t N w R.length+2 ∧
      PortPeelABI.Output t S N w D ptr xs X Y ∧ xs.Perm (R.map (fun i=>(i,mate i))) ∧
      PortPivotSeries.Legal N (eval S) xs ∧
      Start (bitmapImage t front back ret) u (pack ctrl Y ret)
        (n+PortBitmapCompact.fee N+PortPeelLead.fee t N w R.length) := by
  obtain ⟨mid,trace,view⟩:=PortBitmapCompact.run buffer count rN ptrAt area flags
  obtain ⟨tail,shape⟩:=bitmapImageSplit t front back ret
  have first := pre
  rw [shape] at first
  obtain ⟨m,fee,st,actual⟩:=WordRAM.FieldCPU.run sc C H weights front tail
    (afterBitmap t front).length trace first (room.down (Nat.le_add_right _ _))
  rw [←shape] at actual st
  have restart : Start (bitmapImage t front back ret) u (pack ctrl mid (afterBitmap t front).length)
      (n+PortBitmapCompact.fee N) := by
    have q (v : Nat) (v0 : v≤n+m) : v≤n+PortBitmapCompact.fee N := by omega
    exact ⟨⟨Nat.le_trans next (Nat.le_add_right ..),fun i=>q _ (st.moves.2 i)⟩,
      q _ st.prog,q _ st.rows,q _ st.pairs,q _ st.columns⟩
  have perm := PortBitmap.pair nd bounded
  have len := perm.1.length_eq
  have proper := (PortBitmap.same nd bounded).nodup_iff.mpr nd
  have fits : Small b (n+PortBitmapCompact.fee N+PortPeelLead.fee t N w (PortBitmap.order N R).length) := by
    rwa [len]
  obtain ⟨Y,xs,j,finish,bill,out,seq,legal,after⟩:=solveNative sc t C H weights (afterBitmap t front) back
    view.buffer square view.input (by rwa [len]) proper (PortBitmap.unique nd bounded unique)
    (PortBitmap.boundBoth N R K) restart (Nat.le_trans returns (Nat.le_add_right ..)) fits
  rw [len] at bill after
  have keep : PortPeelABI.Guard t N D ptr X Y :=
    ⟨Nat.le_trans view.guard.base out.guard.base, fun i lo hi side=>
      (out.guard.fixed _ lo (Nat.lt_of_lt_of_le hi view.guard.base) side).trans (view.guard.fixed _ lo hi side),
      fun i lo hi=>(out.guard.field _ lo (Nat.lt_of_lt_of_le hi view.guard.base)).trans (view.guard.field _ lo hi)⟩
  exact ⟨Y,xs,m+1+j,actual.append finish,by omega,⟨out.buffer,out.queue,out.first,out.archive,keep⟩,
    seq.trans (perm.1.map _),legal,after⟩

#print axioms bitmapNative
end WordRAM.FieldCPU.ContactPeel
