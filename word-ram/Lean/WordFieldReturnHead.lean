import WordFieldReturnSizes
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootGate (save ownEnv)
open Reentry (Restarted ReadyFile)
open Centers (Control)
open Native (TripleTable)
variable {w₀ K pc:Nat} {V:Store} {M:Nat→Int}

open Probe (index)
local notation "N₀" => PortBill.physical

structure Knobs (ρ:Env b) (c:Cursor sc u) (r w₀:Nat) :Prop
    extends Locate.Setup ρ u (N₀ u.n) (C₀ c) where
  used : atReg ρ .old (T₀ c)
  row : atReg ρ .blk (after c).line.desk.shelf.rows.length
  col : atReg ρ .ti (after c).line.desk.shelf.cols.length
  stored : atReg ρ .seen r
  width : atReg ρ .width w₀
  cuts : atReg ρ .inner (C₀ c)
  rank : atReg ρ .outer u.m
  clock : atReg ρ .hit (Reentry.size c)
  dig : atReg ρ .dig 0

def tune : List Code := [
  .compute false .terms (plus .outer .scale),
  .compute false .seen (.reg .blocks),
  .compute false .tj (.reg .inner),
  .compute false .ti countE,
  .compute false .old (plus .ti .ti),
  .compute false .blocks (diff .ti .inner),
  .lit .outer 64,
  .compute false .outer rankE,
  .compute false .blk (plus .outer .inner),
  .compute false .ti (diff .old .blk)]


structure Base (ρ:Env b) (c:Cursor sc u) (r w₀:Nat) :Prop
    extends Locate.Setup ρ u (N₀ u.n) (C₀ c) where
  used : atReg ρ .old (T₀ c)
  stored : atReg ρ .seen r
  width : atReg ρ .width w₀
  cuts : atReg ρ .inner (C₀ c)
  clock : atReg ρ .hit (Reentry.size c)
  dig : atReg ρ .dig 0

theorem headAt (legal:u.Legal) (front back:List Code) (pc:Small b (front.length+9))
    (a:Control H (Reentry.size c) (Reentry.size c) (N₀ u.n+1) 0 (after c).book.cs.length)
    (tab:TripleTable H V M (Reentry.size c) r w₀ K):
    ∃Y, Run codec I (front++tune++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+6))) 44 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ Base Y.env c r w₀:=by
  let L:=save H .terms (N₀ u.n)
  let D:=save L .seen r
  let A:=save D .tj (C₀ c)
  let B:=save A .ti (grand u+C₀ c:Nat)
  let P:=save B .old (T₀ c)
  let Q:=save P .blocks (grand u)
  have d:=sizes c
  have eq:=d.split
  have lm:=d.bound
  have l:=(WordAudit.sizes legal).2.1
  have n:Small b (N₀ u.n):=a.top.small.down (by omega)
  have g:Small b (grand u+C₀ c):=n.down (by omega)
  have cn:=a.const
  have cut:atReg H.env .inner (C₀ c):=by rw [←cs];exact a.count
  have ent (i:Nat) (m:i<10):=WordBootCell.embedded front tune back i m
  have ok (i:Nat) (m:i<10):=pc.down (show front.length+i≤front.length+9 by omega)
  have e₀:Eval H.main H.env (plus .outer .scale) (N₀ u.n) 3:=by
    have t:=Eval.add (h:=H.main) (var_read a.top) (var_read cn.neg) (by unfold Small at n;unfold Fits;omega)
    rw [show ((N₀ u.n+1:Nat):Int)+ -1=N₀ u.n by omega] at t
    exact t
  have t₀:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.terms)
    (ok 0 (by decide)) (ent 0 (by decide)) e₀ e₀.fits
  have t₁:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=L) (r:=.seen)
    (ok 1 (by decide)) (ent 1 (by decide)) (var_read tab.br) tab.br.fit
  have t₂:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.tj)
    (ok 2 (by decide)) (ent 2 (by decide)) (var_read cut) cut.fit
  have e₃:=pairCount (h:=A.main) (ρ:=A.env) (c:=c) ⟨cn.one,cn.neg,cn.space⟩ a.dst
  have t₃:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.ti)
    (ok 3 (by decide)) (ent 3 (by decide)) e₃ e₃.fits
  have b₁:atReg B.env .ti (grand u+C₀ c:Nat):=ownEnv A .ti e₃.fits
  have e₄:=addAt (h:=B.main) b₁ b₁ (d:=T₀ c) (by omega) (n.down (by omega))
  have t₄:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=B) (r:=.old)
    (ok 4 (by decide)) (ent 4 (by decide)) e₄ e₄.fits
  have e₅:=difference (ρ:=P.env) (h:=P.main) (s:=.ti) (t:=.inner) (d:=grand u)
    (m:=grand u+C₀ c) (n:=C₀ c) ⟨cn.one,cn.neg,cn.space⟩ b₁ cut rfl
  have t₅:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=P) (r:=.blocks)
    (ok 5 (by decide)) (ent 5 (by decide)) e₅ e₅.fits

  exact ⟨Q,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.one t₅))))),rfl,rfl,
    ⟨⟨⟨cn.one,cn.neg,cn.space⟩,ownEnv H .terms e₀.fits,ownEnv P .blocks e₅.fits,ownEnv D .tj cut.fit,g⟩,
      ownEnv B .old e₄.fits,ownEnv L .seen tab.br.fit,tab.bw,cut,a.dst,a.dig⟩⟩

#print axioms headAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

