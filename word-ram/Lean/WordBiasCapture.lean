import WordBiasOrigin
import WordBiasUpdate
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)
open WordBootGate (captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {L R : Nat→Nat} {N : Nat} {left right : Adr}


def prep (left right : Adr) : List Code :=
  [.capture .ti left,.capture .tj right,
   .compute false .outer (.load .label .zero (.reg .ti) .zero),
   .compute false .inner (.load .coeff .zero (.reg .ti) .zero),
   .compute false .old (.load .label .zero (.reg .tj) .zero),
   .compute false .seen (.load .coeff .zero (.reg .tj) .zero),
   .lit .labels 1,.lit .scale (-1)]

def entries : List (Expr × Expr) :=
  [(.reg .outer,.reg .scale),(.reg .inner,.reg .scale),
   (.reg .old,.reg .scale),(.reg .seen,.reg .scale)]

structure ReadyAt (H : File b) (m : Nat) : Prop where
  top : atReg H.env .hit m
  blk : atReg H.env .blk 0
  dig : atReg H.env .dig 0

private theorem read {h : Mem b} {ρ : Env b} {Q : Reg} {B : Bank}
    (p : atReg ρ Q i) (e : get h B 0 i 0=j) :
    Eval h ρ (.load B .zero (.reg Q) .zero) j 4 := by
  rw [←e]
  exact .load zero_read (var_read p) zero_read

open WordBootGate (save)
theorem setupAt (front tail : List Code) (pc : Small b (front.length+7))
    (p : Chosen sc u a V M dec L R N (labelAt σ left) (labelAt σ right) X)
    (st : StateOf H V M m r w K L R N) (cfg : ReadyAt H m) (size : Small b 66) :
    ∃D,Run C I (front++prep left right++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+8))) 32 ∧
      TripleTable D V M m r w K ∧ ReadyAt D m ∧ Low32.Const D.env ∧
      Dynamic.Feed D entries (debt L R (labelAt σ left) (labelAt σ right)) ∧
      D.main .gram=H.main .gram := by
  obtain ⟨_,_,_,l,r⟩:=p.content
  obtain ⟨li,e₁⟩:=st.tags.left _ l.pos l.live
  obtain ⟨ri,e₂⟩:=st.tags.right _ l.pos l.live
  obtain ⟨lj,e₃⟩:=st.tags.left _ r.pos r.live
  obtain ⟨rj,e₄⟩:=st.tags.right _ r.pos r.live
  let il := labelAt σ left
  let ir := labelAt σ right
  let A:=save H .ti il
  let B:=save A .tj ir
  let E:=save B .outer (L il)
  let G:=save E .inner (R il)
  let J:=save G .old (L ir)
  let Y:=save J .seen (R ir)
  let Z:=save Y .labels 1
  let D:=save Z .scale (-1)
  have ok (j : Nat) (hj : j<8) := pc.down (show front.length+j≤front.length+7 by omega)
  have ent (j : Nat) (hj : j<8) := WordBootCell.embedded front (prep left right) tail j hj
  have lb : atReg B.env .ti il:=ownEnv H .ti (captured σ left)
  have rb : atReg B.env .tj ir:=ownEnv A .tj (captured σ right)
  have lim (j : Nat) (lt : j<m) := nat_fits (cfg.top.small.down (Nat.le_of_lt lt))
  have l₁:=lim _ li;have l₂:=lim _ ri;have l₃:=lim _ lj;have l₄:=lim _ rj
  have f1 : Fits b 1 := size.down (by decide)
  have f2 : Fits b (-1) := size.down (by decide)
  have t0:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=left)
    (ok 0 (by decide)) (ent 0 (by decide))
  have t1:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.tj) (a:=right)
    (ok 1 (by decide)) (ent 1 (by decide))
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.outer)
    (ok 2 (by decide)) (ent 2 (by decide))
    (read (ρ:=B.env) (Q:=.ti) lb e₁) l₁
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.inner)
    (ok 3 (by decide)) (ent 3 (by decide))
    (read (ρ:=E.env) (Q:=.ti) lb e₂) l₂
  have t4:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.old)
    (ok 4 (by decide)) (ent 4 (by decide))
    (read (ρ:=G.env) (Q:=.tj) rb e₃) l₃
  have t5:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.seen)
    (ok 5 (by decide)) (ent 5 (by decide))
    (read (ρ:=J.env) (Q:=.tj) rb e₄) l₄
  have t6:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (dst:=.labels)
    (ok 6 (by decide)) (ent 6 (by decide)) f1
  have t7:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.scale)
    (ok 7 (by decide)) (ent 7 (by decide)) f2
  have neg : atReg D.env .scale (-1) := ownEnv Z .scale f2
  have a₁ : atReg D.env .outer (L il) := ownEnv B .outer l₁
  have a₂ : atReg D.env .inner (R il) := ownEnv E .inner l₂
  have a₃ : atReg D.env .old (L ir) := ownEnv G .old l₃
  have a₄ : atReg D.env .seen (R ir) := ownEnv J .seen l₄
  have op:=Bias.readReg neg (by decide) (by decide)
  have table:=st.store
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.more t6 (.one t7))))))),
    ⟨table.br,table.bw,table.aux,table.main,table.norm,table.size⟩,
    ⟨cfg.top,cfg.blk,cfg.dig⟩,⟨ownEnv Y .labels f1,neg,size⟩,?_,rfl⟩
  exact .cons (Bias.readReg a₁ (by decide) (by decide)) op
    (.cons (Bias.readReg a₂ (by decide) (by decide)) op
      (.cons (Bias.readReg a₃ (by decide) (by decide)) op
        (.cons (Bias.readReg a₄ (by decide) (by decide)) op .nil)))

#print axioms setupAt
end Origin
end WordRAM.Native
