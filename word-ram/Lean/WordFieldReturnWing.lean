import WordGaugePhoto
import WordFieldRosterIssue
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}


open WordRelative.Source

variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {R L:Nat} {H B:File b}

def side:Expr:=.load .gram (lit 8) (lit 14) (.reg .dig)
def second:Expr:=.add (inc .tj) (.reg .labels)
def wing:List Code:=[
 .compute false .outer (.reg .blocks),.compute false .blocks (.reg .blk),
 .compute false .inner (.reg .width),.compute false .width (.reg .hit),
 .compute false .hit (.reg .inner),
 .compute false .seen (.test side second (inc .tj)),.compute false .dig (.test side (inc .tj) second),
 .compute false .tj (inc .tj)]
def reset:List Code:=[.compute false .blocks (.reg .outer),.compute false .width (.reg .hit)]

structure Stored (ρ:Env b) (R L:Nat):Prop where
  blocks:atReg ρ .outer R
  width:atReg ρ .hit L

structure Source (H:File b) (g:Birth F P) (i j R L:Nat):Prop where
  old:atReg H.env .blocks R
  wid:atReg H.env .width L
  left:atReg H.env .blk i
  right:atReg H.env .hit j
  stem:atReg H.env .dig g.root
  fresh:atReg H.env .tj g.tip
  cn:Const H.env
  bud:g.bud=g.tip+1
  mem:get H.main .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1
  fit:Small b (g.tip+2)

structure Armed (ρ:Env b) (g:Birth F P) (i j R L:Nat):Prop where
  stored:Stored ρ R L
  cn:Const ρ
  blocks:atReg ρ .blocks i
  width:atReg ρ .width j
  first:atReg ρ .dig (dir g.link.1)
  last:atReg ρ .seen (dir g.link.2)
  tip:atReg ρ .tj (dir g.tip)

theorem values (cn:Const ρ) (stem:atReg ρ .dig g.root) (fresh:atReg ρ .tj g.tip)
    (bud:g.bud=g.tip+1) (read:get h .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1)
    (fit:Small b (g.tip+2)):
    ∃p q, p+q=106 ∧
      Eval h ρ (.test side second (inc .tj)) (dir g.link.2) p ∧
      Eval h (bind ρ .seen (dir g.link.2)) (.test side (inc .tj) second) (dir g.link.1) q ∧
      Small b (dir g.link.1) ∧ Small b (dir g.link.2):=by
  have both (v:Env b) (c:Const v) (s:atReg v .dig g.root) (f:atReg v .tj g.tip):
      Eval h v side (if g.root∈g.desk.shelf.rows then 0 else 1) 48 ∧
      Eval h v (inc .tj) (g.tip+1:Nat) 3 ∧ Eval h v second (g.tip+2:Nat) 5:=by
    have l:=Ingest.Const.incAt (h:=h) c _ f (fit.down (by omega))
    refine ⟨read ▸ (show Eval h v side (get h .gram 8 14 g.root) 48 from
      .load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read s)),l,?_⟩
    change Eval h v second (↑((g.tip+1)+1:Nat):Int) _
    rw [Int.natCast_add,Int.natCast_one]
    exact .add l (var_read c.one) (by
      rw [←Int.natCast_one,←Int.natCast_add];exact nat_fits fit)
  obtain ⟨r₁,i₁,j₁⟩:=both _ cn stem fresh
  obtain ⟨r₂,i₂,j₂⟩:=both (bind ρ .seen (dir g.link.2)) ⟨cn.one,cn.neg,cn.space⟩ stem fresh
  by_cases l:g.root∈g.desk.shelf.rows
  · simp only [Birth.link,joint,ite_eq_left l,bud,dir] at r₁ r₂ i₂ j₂ ⊢
    exact ⟨54,52,rfl,.yes r₁ j₁,.yes r₂ i₂,fit.down (by omega),fit⟩
  simp only [Birth.link,joint,ite_eq_right l,bud,dir] at r₁ r₂ i₂ j₂ ⊢
  exact ⟨52,54,rfl,.no r₁ (by decide) i₁,.no r₂ (by decide) j₂,fit,fit.down (by omega)⟩

#print axioms values

theorem orient (front tail:List Code) (room:Small b (front.length+7)) (a:Source H g i j R L):
    ∃Y,Run codec I (front++wing++tail) (atPC σ H front.length)
        (.step (atPC σ Y (front.length+8))) 130 ∧
      Armed Y.env g i j R L ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      Y.env .terms=H.env .terms ∧ Y.env .blk=H.env .blk ∧ Y.env .old=H.env .old:=by
  have entry (t:Nat) (mt:t<8):=WordBootCell.embedded front wing tail t mt
  have space (t:Nat) (mt:t<8):=room.down (show front.length+t≤front.length+7 by omega)
  let A:=save H .outer R
  let B:=save A .blocks i
  let C:=save B .inner L
  let D:=save C .width j
  let E:=save D .hit L
  let F₀:=save E .seen (dir g.link.2)
  let G:=save F₀ .dig (dir g.link.1)
  let Y:=save G .tj (dir g.tip)
  have ow:atReg C.env .inner L:=ownEnv B .inner a.wid.fit
  have cn:Const E.env:=⟨a.cn.one,a.cn.neg,a.cn.space⟩
  obtain ⟨p,q,eq,v,w,l,r⟩:=values (h:=H.main) (g:=g) cn a.stem a.fresh a.bud a.mem a.fit
  have sf:Small b (dir g.tip):=a.fit.down (by unfold dir;omega)
  have tip:=Ingest.Const.incAt (h:=H.main) (ρ:=G.env) ⟨a.cn.one,a.cn.neg,a.cn.space⟩ .tj (show atReg G.env .tj g.tip from a.fresh) sf
  have r0:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.outer) (space 0 (by decide))
    (entry 0 (by decide)) (var_read a.old) a.old.fit
  have r1:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.blocks) (space 1 (by decide))
    (entry 1 (by decide)) (var_read a.left) a.left.fit
  have r2:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=B) (r:=.inner) (space 2 (by decide))
    (entry 2 (by decide)) (var_read a.wid) a.wid.fit
  have r3:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=C) (r:=.width) (space 3 (by decide))
    (entry 3 (by decide)) (var_read a.right) a.right.fit
  have r4:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.hit) (space 4 (by decide))
    (entry 4 (by decide)) (var_read ow) a.wid.fit
  have r5:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=E) (r:=.seen) (space 5 (by decide))
    (entry 5 (by decide)) v (nat_fits r)
  have r6:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=F₀) (r:=.dig) (space 6 (by decide))
    (entry 6 (by decide)) w (nat_fits l)
  have r7:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=G) (r:=.tj) (space 7 (by decide))
    (entry 7 (by decide)) tip (nat_fits sf)
  refine ⟨Y,?_,⟨⟨ownEnv H .outer a.old.fit,ownEnv D .hit a.wid.fit⟩,⟨cn.one,cn.neg,cn.space⟩,
    ownEnv A .blocks a.left.fit,ownEnv C .width a.right.fit,ownEnv F₀ .dig (nat_fits l),
    ownEnv E .seen (nat_fits r),ownEnv G .tj (nat_fits sf)⟩,rfl,rfl,rfl,rfl,rfl⟩
  rw [show 130=3+(3+(3+(3+(3+(p+2+(q+2+5)))))) by omega]
  exact .more r0 (.more r1 (.more r2 (.more r3 (.more r4 (.more r5 (.more r6 (.one r7)))))))

theorem restore (front tail:List Code) (room:Small b (front.length+1)) (s:Stored H.env R L):
    ∃Y,Run codec I (front++reset++tail) (atPC σ H front.length)
        (.step (atPC σ Y (front.length+2))) 6 ∧
      atReg Y.env .blocks R ∧ atReg Y.env .width L ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      ∀r,r≠.blocks → r≠.width → Y.env r=H.env r:=by
  let A:=save H .blocks R
  let B:=save A .width L
  have t₀:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.blocks)
    (room.down (show front.length+0≤front.length+1 by omega)) (WordBootCell.embedded front reset tail 0 (by decide))
    (var_read s.blocks) s.blocks.fit
  have t₁:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.width)
    room (WordBootCell.embedded front reset tail 1 (by decide))
    (var_read s.width) s.width.fit
  refine ⟨B,.more t₀ (.one t₁),ownEnv H .blocks s.blocks.fit,ownEnv A .width s.width.fit,rfl,rfl,?_⟩
  intro r h g
  simp only [B,A,save,bind,ite_eq_right h,ite_eq_right g]

#print axioms orient
#print axioms restore
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
