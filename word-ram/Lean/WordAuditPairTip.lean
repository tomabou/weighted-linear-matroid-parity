import WordAuditPairApplied
namespace WordAudit.Pairs.Reply
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

open RollCode (Tape pack setI)
open WordRAM.FieldCPU (Start state)
open StencilPort (header)
open StencilRelink (Buffer)
open PortChart.Exit.Doorway.Resident (Panel Peeled)
variable {X Z:Tape F} {ctrl:Ctrl F P} {tab:TensorBlocks.Table} {W ptr ret:Nat}
    {T:FiveStore.Store F} {rows cols:List Nat}


structure Entered (h:Mem b) (q:Tiles) (g:Nat):Prop extends Chrono.Trail.Narrow h q g where
  tip:get h .gram 8 10 q.t=q.mate q.t
theorem entered (r:Realized sc u x k t) (a:Panel Q x.pre.line.desk.shelf rows cols)
    (perm:ps.Perm (rows.map (fun i=>(name i,name ((Q).mate i))))) (d:Done ps name x.pre.line Q h)
    (fr:Residue a' h x.pre.line Q) (half:Half M a' N x.pre.line name Q g)
    (sm:Small b 66):Entered h Q g:=by
  refine ⟨narrow r a perm d fr half sm,?_⟩
  have lay:(Q).Layout _:=r.sites.lay
  have tip:(Q).t∈(Q).ports:=Tiles.listed.mpr ⟨lay.tip,.inl rfl⟩
  have ng:(Q).t≠(Q).g:=Ne.symm lay.apart
  exact match_all Q a (Doorway.Resident.clipped r.sites.door r.sites.lay rfl rfl rfl a)
    perm d (Q).t tip ng

#print axioms entered
theorem nativePlus (L:Lines b pc (code pc) prog)
    (c:Const S.env) (a:Aim S.main x.pre.line name N)
    (r:Realized sc u x k t) (panel:Panel Q x.pre.line.desk.shelf rows cols)
    (half:Half M S.main N x.pre.line name Q g)
    (v:Peeled tab T N W ptr p name Q rows Z X) (lo:28<p)
    (high:28<X.ix (header tab+1))
    (pre:Start prog u (pack ctrl X ret) n) (size:Small b n) (base:pc+7≤n):
    ∃Y,Run C I prog (state C S (pack ctrl X pc))
        (.step (state C Y (pack ctrl (consumed X) (pc+7)))) (265*rows.length+1) ∧
      Start prog u (pack ctrl (consumed X) (pc+7)) n ∧ Buffer tab T N W ptr (consumed X) ∧
      Const Y.env ∧ Y.aux=S.aux ∧ Residue S.main Y.main x.pre.line Q ∧
      Entered Y.main Q g:=by
  have small (i:Nat):Small b (X.ix i):=size.down (pre.moves.2 _)
  obtain ⟨ps,perm,q⟩:=queue C ctrl pc small v lo
  have len:=perm.length_eq.trans (List.length_map _)
  have ok:=legal Q panel (Doorway.Resident.clipped r.sites.door r.sites.lay rfl rfl rfl panel) perm
  obtain ⟨τ,Y,path,frame,stop,ready,aux,h,d⟩:=scan (C:=C) (I:=I) L c a q ok
  refine ⟨Y,?_,remaining pre base,protectedBuf v.buffer high,ready,aux,h,entered r panel perm d h half c.space⟩
  unfold atPC at path
  rw [len,repack frame stop (c.space.down (by decide))] at path
  exact path

#print axioms nativePlus
open PortBill (physical)
open WordRAM.FieldCPU (env)
open WordRAM.FieldCPU.Arena (Shown pinned liftTape)
open Doorway.Resident (quotation)
open FieldCPU.Mating (place link)
variable {front back:List Code} {top:Nat} {weights:Ix b→Word b}
local notation "nd" => physical u.n

local notation "pc₀" => start front tab
theorem appliedPlus (r:Realized sc u x k t) (a:Aim S.main x.pre.line name nd)
    (low:2≤nd) (c:Const S.env) (dst:index σ 26=p) (last:index σ 19=nd)
    (half:Half M S.main nd x.pre.line name Q g)
    (le:header tab≤ptr) (pos:p=ptr+60*nd) (high:p+2*nd≤X.ix (header tab+1))
    (shown:Shown C ctrl tab nd ptr X σ n) (buf:Buffer tab T nd W ptr X)
    (cap:nd≤64*W*W) (model:WordField.Model x.pre.line name top T)
    (size:x.pre.line.desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nd)
    (space:Small b (n+quotation tab nd W (Q).units.length))
    (fit:pc₀+7≤n)
    (pre:Start (attach front back tab) u (pack ctrl X (front.length+24)) n):
    ∃(Y:File b) (Z:Tape F) (q j:Nat),
      Run C (env C u weights) (attach front back tab) (atPC σ S front.length)
        (.step (state C Y (pack ctrl Z (pc₀+7)))) q ∧
      q≤615*nd+8+quotation tab nd W (Q).units.length ∧
      j≤quotation tab nd W (Q).units.length ∧
      Start (attach front back tab) u (pack ctrl Z (pc₀+7)) (n+j) ∧
      Buffer tab T nd W ptr Z ∧
      (∀i,Small b i→header tab≤i→(i<p ∨ p+2*nd≤i)→Z.ix i=index σ i) ∧
      (∀i,3≤i→Z.mem i=X.mem i) ∧ Const Y.env ∧ Y.aux=S.aux ∧ Residue S.main Y.main x.pre.line Q ∧
      Entered Y.main Q g:=by
  have sm:Small b n:=space.down (by omega)
  have room:Small b (front.length+24):=sm.down pre.moves.1
  have floor:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have base:28<p:=by omega
  obtain ⟨τ,H,Z,q,j,R,K,read,fee,jlim,post,panel,ans,fixed,cn,main,aux⟩:=
    Lane.peeled (pre₀:=r.pre) (front:=front) (back:=code pc₀++back) (ret:=pc₀) (weights:=weights)
      r.sites low c dst last half.toFlags a.decode le pos high shown buf cap model size hp ceil room space pre
  have amt:X.ix (header tab+1)≤n:=pre.moves.2 _
  have hi:28<Z.ix (header tab+1):=by
    have sh:Small b (header tab+1):=sm.down (by omega)
    rw [fixed _ sh (by omega) (by omega),shown.keep _ sh (by unfold pinned;omega)]
    omega
  have ok:Aim H.main x.pre.line name nd:=by rw [main];exact a
  have draft:Half M H.main nd x.pre.line name Q g:=by rw [main];exact half
  obtain ⟨Y,path,start',buffer,lit,eq,res,route⟩:=nativePlus (C:=C) (I:=env C u weights)
    (lines front back tab (sm.down fit)) cn ok r panel draft ans base hi post
    (space.down (Nat.add_le_add_left jlim n)) (by omega)
  have bound:R.length≤nd:=by
    have len:=panel.nd.length_le_of_subset (l₂:=x.pre.line.desk.shelf.axes)
      (fun _ m=>List.mem_append.mpr ((List.mem_append.mp m).imp
        (fun z=>panel.row z) (fun z=>panel.col z)))
    rw [List.length_append] at len
    unfold PortBill.physical;omega
  rw [main] at res
  refine ⟨Y,consumed Z,_,j,read.append path,?_,jlim,start',buffer,?_,ans.field,lit,
    eq.trans aux,res,route⟩
  · change q≤350*nd+7+quotation tab nd W (Q).units.length at fee
    omega
  intro i si ge out
  rw [safe _ (by omega)]
  exact fixed i si ge out

#print axioms appliedPlus
end WordAudit.Pairs.Reply
