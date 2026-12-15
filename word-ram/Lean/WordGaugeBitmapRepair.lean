import WordGaugeBitmapRise
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Fresh
def afterPatch (T:TensorBlocks.Table) (slot:Bool) (front:List Code):=
  afterWrite T (front++Recover.code T slot front.length)
theorem patchLen (T:TensorBlocks.Table) (slot:Bool) (front:List Code):
    (afterPatch T slot front).length=front.length+89:=by
  rw [afterPatch,afterLen,List.length_append];rfl
def fullFee (T:TensorBlocks.Table) (slot:Bool) (c:Cursor sc u):=Recover.fee T slot u + charge T c

theorem repaired (slot:Bool) (front back:List Code) (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (s:Panels B.main c name)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (cell:X.ix (Recover.atCell T slot u)=nodes u)
    (sp:Small b (Recover.atCell T slot u)) (extent:limit T u≤X.ix (header T+1))
    (pre:Start (afterPatch T slot front++back) u (pack ctrl X front.length) n)
    (high:front.length+89≤n) (fit:Small b (n+Recover.fee T slot u)):
    let L:=afterPatch T slot front
    ∃(A:File b) (Y:RollCode.Tape F) (j:Nat),
      Run codec I (L++back) (state codec B (pack ctrl X front.length))
        (.step (state codec A (pack ctrl Y L.length))) j ∧
      j≤fullFee T slot c ∧ Start (L++back) u (pack ctrl Y L.length) (n+j) ∧
      Buffer T S (physical u.n) t (directory T u.n) Y ∧
      Y.ix (StencilPivotCursor.key (directory T u.n) (physical u.n)+3)=nodes u ∧
      queueBase T u+2*physical u.n≤Y.ix (header T+1) ∧
      PortBitmap.Marked (physical u.n) (queueBase T u)
        ((src c).board.X++(src c).board.C) ((src c).board.Y++(src c).board.T) Y ∧
      Charged c A A L₀ R₀ w₀ K ∧ A.main=B.main ∧ A.aux=B.aux ∧
      (∀i,(i<27∨36<i)→i≠16→i≠register T u→(i<queueBase T u∨limit T u≤i)→Y.ix i=X.ix i) ∧
      Y.mem=X.mem ∧ Y.ix 16=grand u:=by

  intro L
  let q:=L++back
  let v:=Recover.code T slot front.length
  let init:=front++v
  let σ:=lower b codec (pack ctrl X front.length)
  let τ:=Recover.patch σ T slot u
  have ls:init.length=front.length+19:=by unfold init;rw [List.length_append];rfl
  have atInit:Site q b front.length v:=by
    refine ⟨fit.down (show front.length+19≤_ by omega),fun i hi=>?_⟩
    have h:q=front++v++(guardCode T++(second T (init.length+6)++back)):=by
      simp only [q,L,afterPatch,afterWrite,v,init,List.append_assoc]
    rw [h];exact WordBootCell.embedded _ _ _ _ hi
  have sn:Small b n:=fit.down (by omega)
  have idx (i:Nat) (si:Small b i):read σ i=X.ix i:=stateIndex codec si (sn.down (pre.moves.2 i))
  have sh:Small b (header T):=sp.down (by unfold Recover.atCell Recover.stem;omega)
  obtain ⟨A,run,f,eq,g,off⟩:=Recover.rise (codec:=codec) (I:=I) (σ:=σ)
    atInit legal (WordRelative.Source.cycle c).1.restart.present.even w.reg.fixed
    ((idx _ sh).trans buf.live.dim) ((idx _ sp).trans cell) sp
  let Z:=liftTape X τ
  have pair (i:Nat) (si:Small b i) (ne:i≠16):read τ i=X.ix i:=(off _ si ne).trans (idx _ si)
  obtain ⟨ev,pre₁,bf,fix,mem⟩:=reloadMarked pre sn buf extent (show front.length+19≤n by omega)
    run (fun i si a=>pair _ si (by have:=a.1;omega)) rfl rfl
  have initial:Start (afterWrite T init++back) u (pack ctrl Z init.length) (n+Recover.fee T slot u):=by
    rw [ls];exact pre₁
  have h:Run codec I q (state codec B (pack ctrl X front.length)) (.step (state codec A (pack ctrl Z init.length)))
      (Recover.fee T slot u):=by rw [ls];exact ev
  have h₀:Z.ix 16=grand u:=(show Z.ix 16=read τ 16 from ite_eq_left
    (w.reg.fixed.space.down (by decide))).trans g
  have h₁:limit T u≤Z.ix (header T+1):=by rw [fix _ (Outside.headerAt T u)];exact extent
  obtain ⟨D,Y,j,r,cost,st,b₂,key,area,m,w',d₁,d₂,kept,ma,yes⟩:=native (codec:=codec) (I:=I)
    init back legal re (f.full w) (show Panels A.main c name by rw [eq];exact s) bf h₀ h₁ initial
    (by rw [ls];omega) fit
  refine ⟨D,Y,_,h.append r,Nat.add_le_add_left cost _,?_,b₂,key,area,m,w',d₁.trans eq,d₂.trans f.aux,
    ?_,ma.trans mem,yes⟩
  · rw [←Nat.add_assoc];exact st
  intro i lo ne notR apart
  refine (kept i lo notR apart).trans ?_
  by_cases si:Small b i
  · have z:Z.ix i=read τ i:=ite_eq_left si
    exact z.trans (pair _ si ne)
  exact ite_eq_right si

#print axioms repaired
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
