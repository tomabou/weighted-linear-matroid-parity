import WordFieldReturnRecover
import WordFieldReturnVault
import WordFieldReturnCell
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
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



open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {R L:Nat} {H B:File b}



open Tint.Alumni (vacantE vacant)
variable {v d₀:Nat} {xs:List Nat}


open WordAudit.Pairs

def bankAt (d:Nat):Expr:=.load .gram (lit 8) (lit 26) (.add (.reg .terms) (lit d))
theorem recall (c:Const ρ) (w:atReg ρ .terms N) (sz:Small b (N+2))
    (l:d≤2) (e:get h .gram 8 26 (N+d)=n):Eval h ρ (bankAt d) n (74+2*d):=by
  have size:Small b (N+d):=sz.down (by omega)
  have a:Eval h ρ (.add (.reg .terms) (lit d)) (N+d:Nat) (1+(1+2*d)+1):=by
    rw [Int.natCast_add]
    exact .add (var_read w) (c.literal _ (by omega)) (by rw [←Int.natCast_add];exact nat_fits size)
  rw [show 74+2*d=17+53+(1+(1+2*d)+1)+1 by omega,←e]
  exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) a

structure Began (ρ:Env b) (N i j v R L:Nat):Prop extends Const ρ where
  width:atReg ρ .width L
  left:atReg ρ .blk i
  right:atReg ρ .hit j
  stem:atReg ρ .dig i
  tip:atReg ρ .tj v
  blocks:atReg ρ .blocks R
  terms:atReg ρ .terms N

structure Setup (ρ:Env b) (N i j v R L d k:Nat) (u:Input F P):Prop extends Scatter.Params ρ u N d k where
  width:atReg ρ .width L
  left:atReg ρ .blk i
  right:atReg ρ .hit j
  stem:atReg ρ .dig i
  tip:atReg ρ .seen v
  blocks:atReg ρ .inner R
  removed:atReg ρ .ti k

def collect:List Code:=[
  .compute false .seen (.reg .tj),
  .compute false .inner (.reg .blocks),
  .compute false .tj (.reg .terms),
  .compute false .old (bankAt 2),
  .compute false .ti (bankAt 2),
  .compute false .blocks (bankAt 0),
  .compute false .terms (bankAt 1)]

theorem collectAt (front tail:List Code) (room:Small b (front.length+6))
    (a:Began H.env N i j v R L) (sz:Small b (N+2))
    (z:Build.Hidden H.main N d (grand u) k):
    ∃Y,Run codec I (front++collect++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+7))) 323 ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ Setup Y.env N i j v R L d k u:=by
  have entry (t:Nat) (mt:t<7):=WordBootCell.embedded front collect tail t mt
  have space (t:Nat) (mt:t<7):=room.down (show front.length+t≤front.length+6 by omega)
  let A₁:=save H .seen v
  have r0:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.seen) (space 0 (by decide))
    (entry 0 (by decide)) (var_read (show atReg H.env .tj v from a.tip)) a.tip.fit
  let A₂:=save A₁ .inner R
  have r1:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₁) (r:=.inner) (space 1 (by decide))
    (entry 1 (by decide)) (var_read (show atReg A₁.env .blocks R from a.blocks)) a.blocks.fit
  let A₃:=save A₂ .tj N
  have r2:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₂) (r:=.tj) (space 2 (by decide))
    (entry 2 (by decide)) (var_read (show atReg A₂.env .terms N from a.terms)) a.terms.fit
  let A₄:=save A₃ .old k
  have f3:Fits b k:=by rw [←z.rem];exact Subtype.property _
  have r3:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₃) (r:=.old) (space 3 (by decide))
    (entry 3 (by decide)) (recall (ρ:=A₃.env) (h:=A₃.main) (d:=2) ⟨a.one,a.neg,a.space⟩ a.terms sz (by decide) z.rem) f3
  let A₅:=save A₄ .ti k
  have f4:Fits b k:=by rw [←z.rem];exact Subtype.property _
  have r4:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₄) (r:=.ti) (space 4 (by decide))
    (entry 4 (by decide)) (recall (ρ:=A₄.env) (h:=A₄.main) (d:=2) ⟨a.one,a.neg,a.space⟩ a.terms sz (by decide) z.rem) f4
  let A₆:=save A₅ .blocks d
  have f5:Fits b d:=by rw [←z.off];exact Subtype.property _
  have r5:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₅) (r:=.blocks) (space 5 (by decide))
    (entry 5 (by decide)) (recall (ρ:=A₅.env) (h:=A₅.main) (d:=0) ⟨a.one,a.neg,a.space⟩ a.terms sz (by decide) z.off) f5
  let Y:=save A₆ .terms (grand u)
  have f6:Fits b (grand u):=by rw [←z.size];exact Subtype.property _
  have r6:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₆) (r:=.terms) (space 6 (by decide))
    (entry 6 (by decide)) (recall (ρ:=A₆.env) (h:=A₆.main) (d:=1) ⟨a.one,a.neg,a.space⟩ a.terms sz (by decide) z.size) f6
  exact ⟨Y,.more r0 (.more r1 (.more r2 (.more r3 (.more r4 (.more r5 (.one r6)))))),rfl,rfl,
    ⟨⟨⟨a.one,a.neg,a.space⟩,ownEnv A₅ .blocks f5,ownEnv A₆ .terms f6,ownEnv A₃ .old f3,ownEnv A₂ .tj a.terms.fit⟩,
      a.width,a.left,a.right,a.stem,ownEnv H .seen a.tip.fit,ownEnv A₁ .inner a.blocks.fit,ownEnv A₄ .ti f4⟩⟩

def recover:List Code:=[
  .compute false .terms (.reg .tj),
  .compute false .blocks (.reg .inner),
  .compute false .tj (.reg .seen)]

theorem recoverAt (front tail:List Code) (room:Small b (front.length+2))
    (a:Setup H.env N i j v R L d k u):
    ∃Y,Run codec I (front++recover++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+3))) 9 ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ Began Y.env N i j v R L ∧ atReg Y.env .old k:=by
  have entry (t:Nat) (mt:t<3):=WordBootCell.embedded front recover tail t mt
  have space (t:Nat) (mt:t<3):=room.down (show front.length+t≤front.length+2 by omega)
  let A₁:=save H .terms N
  have r0:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.terms) (space 0 (by decide))
    (entry 0 (by decide)) (var_read (show atReg H.env .tj N from a.lim)) a.lim.fit
  let A₂:=save A₁ .blocks R
  have r1:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₁) (r:=.blocks) (space 1 (by decide))
    (entry 1 (by decide)) (var_read (show atReg A₁.env .inner R from a.blocks)) a.blocks.fit
  let Y:=save A₂ .tj v
  have r2:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A₂) (r:=.tj) (space 2 (by decide))
    (entry 2 (by decide)) (var_read (show atReg A₂.env .seen v from a.tip)) a.tip.fit
  exact ⟨Y,.more r0 (.more r1 (.one r2)),rfl,rfl,
    ⟨⟨a.one,a.neg,a.space⟩,a.width,a.left,a.right,a.stem,
      ownEnv A₂ .tj a.tip.fit,ownEnv A₁ .blocks a.blocks.fit,ownEnv H .terms a.lim.fit⟩,a.loss⟩

#print axioms collectAt
#print axioms recoverAt
end Wing
end Relay
end WordRAM.Native.Low32.Chrono

