import WordOriginGuard
import WordOriginPinned
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

open Carry (remaining)
open Consult.Roster (Slot)


open WordRoll.Buckets (Meta)
open Repack.Active (extension)
variable {ot : Nat→Int}

structure PackedO (G E : File b) (c : Cursor sc u) (L : Nat→Nat→Int) (ot : Nat→Int)
    (dec : Coord→Option Nat) (R w K : Nat) : Prop
    extends Archive E.main (contactAt c).x.harvest u where
  labels : atReg E.env .labels (remaining (contactAt c).x.harvest u+2:Nat)
  pages : ∀p,Small b p→p≠14→∀i j,get E.main .gram p i j=get G.main .gram p i j
  tally : Meta E.main (contactAt c).x.harvest u
  data : ∃V M,TripleTable E V M (remaining (contactAt c).x.harvest u+2) R w K ∧
    WordRoll.Prior sc (contactAt c).x.harvest u L M V dec (remaining (contactAt c).x.harvest u+2) ∧
    Slot sc M V dec (remaining (contactAt c).x.harvest u+2)
      (remaining (contactAt c).x.harvest u+1) (contactAt c).x.line.desk.s.origin ot

def park (pc : Nat) := [Code.execute false archive]++Repack.Active.refreshO (pc+1)
theorem parkLength (pc : Nat) : (park pc).length=17:=rfl

theorem reserveOrigin (front tail : List Code) (space : Small b (front.length+16))
    (z : Done file G c dir) (tab : TripleTable file V M m R width K)
    (live : Repack.Active.Live (contactAt c).x.harvest file.main D₀ m)
    (slots : ∀i∈axes (contactAt c).x,Slot sc M V dec m (D₀ i) ((contactAt c).x.book.p i) (L₀ i))
    (read : labelAt σ (.reg 23)=j)
    (origin : Slot sc M V dec m j (contactAt c).x.line.desk.s.origin ot)
    (limit : Small b (remaining (contactAt c).x.harvest u+2))
    (sm : Small b m) (sr : Small b (2*R)) :
    ∃B q,Run C I (front++park front.length++tail)
      (atPC σ G front.length) (.step (atPC σ B (front.length+17))) q ∧
      q≤112+Repack.Active.fee R (remaining (contactAt c).x.harvest u+2) width ∧
      PackedO G B c L₀ ot dec R width K := by
  let x:=(contactAt c).x
  let n:=remaining x.harvest u
  have eq : n=(axes (Source.after c)).length:=Carry.lengths c
  obtain ⟨Y,ev,frame,stored⟩:=archived z.config G.main
  let A:={G with main:=Y}
  have cfg:=z.config.1
  have holder : TripleTable A V M m R width K := by
    refine ⟨?_,?_,?_,?_,tab.norm,tab.size⟩
    · change atReg G.env .blocks R;unfold atReg;rw [z.blocks];exact tab.br
    · change atReg G.env .width width;unfold atReg;rw [z.width];exact tab.bw
    · change WordRAM.Table G.aux _ _ _ _;rw [z.aux];exact tab.aux
    intro i mi
    change get Y .digit _ _ _=_
    unfold get;rw [frame.digit,z.digit];exact tab.main _ mi
  have pointer : Repack.Active.Live x.harvest Y D₀ m:=by
    refine ⟨live.zero,?_,live.bound⟩
    intro i mi
    have s:=cfg.space.down (show 13≤66 by decide)
    rw [frame.pages _ s (by decide),z.pages _ s (by decide),live.row _ mi]
  have prev : Ingest.previousAt x.harvest u Y n:=by
    intro i mi
    rw [frame.pages _ (cfg.space.down (by decide)) (by decide)]
    exact z.view.prev _ mi
  have reads:=Repack.Active.readPrevious (Source.cycle c).1.restart pointer prev rfl
  have lim : atReg A.env .terms n:=by rw [eq];exact cfg.count
  let pre:=front++[Code.execute false archive]
  have len : pre.length=front.length+1:=by simp [pre]
  let pr:=front++park front.length++tail
  have t₀:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=G) (prog:=pr) (cmd:=archive)
    (space.down (show front.length+0≤front.length+16 by omega))
    (WordBootCell.embedded front (park front.length) tail 0 (by rw [parkLength];decide)) ev
  obtain ⟨B,p,run,cost,bank,num,pages⟩:=Repack.Active.runO (C:=C) (I:=I) (σ:=σ)
    pre tail (space.down (by omega)) reads holder sm sr cfg.toConst lim limit read origin.live
  rw [len] at run
  simp only [pre,pr,park,List.append_assoc] at t₀ run ⊢

  have peq (p i k : Nat) : get B.main .gram p i k=get Y .gram p i k:=by unfold get;rw [pages]
  have pg (p : Nat) (sp : Small b p) (ne : p≠14) (i k : Nat) :
      get B.main .gram p i k=get G.main .gram p i k:=(peq _ _ _).trans (frame.pages p sp ne _ _)
  refine ⟨B,_,.more t₀ run,Nat.add_le_add_left cost _,
    ⟨(peq _ _ _).trans stored.width,(peq _ _ _).trans stored.cuts,(peq _ _ _).trans stored.size⟩,
    num,pg,⟨⟨?_,?_,?_⟩,?_,?_,(peq _ _ _).trans stored.size⟩,_,_,bank,?_,?_⟩
  · intro i mi;exact (pg 6 (cfg.space.down (by decide)) (by decide) _ _).trans (z.view.mark _ mi)
  · intro i mi;exact (pg 6 (cfg.space.down (by decide)) (by decide) _ _).trans (z.view.turn _ mi)
  · intro i mi;exact (pg 6 (cfg.space.down (by decide)) (by decide) _ _).trans (z.view.shift _ mi)
  · intro l ml i mi;exact (pg 4 (cfg.space.down (by decide)) (by decide) _ _).trans (z.view.mask _ ml _ mi)
  · intro l ml
    have jj : l<(Source.after c).book.cs.length:=by
      change l<((reserve (contactAt c).x.harvest.board).cs.map _).length
      rw [List.length_map];exact ml
    have t:=z.index.tipAt _ jj
    rw [Flat.key,(renew c).1,List.getElem?_eq_getElem (by simpa using jj),List.getElem_range] at t
    exact (pg 2 (cfg.space.down (by decide)) (by decide) _ _).trans t
  · intro i mi
    have a:=slots _ (WordOrbit.Packed.priorAxis (Source.cycle c).1.restart mi)
    have diff : i+1≠n+1:=by change i<n at mi;omega
    refine ⟨by omega,?_,?_⟩
    · simp only [Function.comp_apply,extension,ite_eq_right diff,Repack.Active.sources];exact a.main
    intro k;simp only [Function.comp_apply,extension,ite_eq_right diff,Repack.Active.sources];exact a.dig _
  refine ⟨by omega,?_,?_⟩
  · simp only [Function.comp_apply,extension,n,x,ite_true];exact origin.main
  intro k;simp only [Function.comp_apply,extension,n,x,ite_true];exact origin.dig _

#print axioms reserveOrigin
end Roster
end Salary
end WordRAM.Native.Low32

