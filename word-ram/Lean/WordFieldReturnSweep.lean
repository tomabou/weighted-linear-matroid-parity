import WordFieldReturnTune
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


open Salary.Gather (putMem)

def sweep:List Code:=[
   .execute false gather, .compute false .tj (diff .ti .inner),
   .compute false .ti (.reg .outer), .execute false markCode,
   .compute false .tj (.reg .blocks), .execute false Station.form.op,
   .compute false .blocks (.reg .seen),.lit .old 1,.lit .terms 4,.lit .blk 0]

def sweepCost (N C T:Nat):=32+gatherFee N C T+markFee N C+colorFee N

structure Returned (ρ:Env b) (c:Cursor sc u) (r w₀:Nat):Prop extends Const ρ where
  br:atReg ρ .blocks r
  bw:atReg ρ .width w₀
  wall:atReg ρ .hit (Reentry.size c)
  blk:atReg ρ .blk 0
  dig:atReg ρ .dig 0
  counter:atReg ρ .old 1
  terms:atReg ρ .terms 4

theorem sweepAt (legal:u.Legal) (front back:List Code) (pc:Small b (front.length+9))
    (a:Knobs H.env c r w₀) (s:Trace H.main (N₀ u.n) c) (cap:Small b (N₀ u.n+1)):
    ∃Y q, Run codec I (front++sweep++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+10))) q ∧ q≤sweepCost (N₀ u.n) (C₀ c) (T₀ c) ∧
      Y.aux=H.aux ∧ Clear H.main Y.main ∧ Output Y.main (N₀ u.n) c ∧ Returned Y.env c r w₀:=by
  have d:=sizes c
  have bound:T₀ c≤N₀ u.n:=by have:=(WordAudit.sizes legal).2.1;have:=d.bound;omega
  have ent (i:Nat) (m:i<10):=WordBootCell.embedded front sweep back i m
  have ok (i:Nat) (m:i<10):=pc.down (show front.length+i≤front.length+9 by omega)
  obtain ⟨h,q,e₀,f₀,keep₀,k⟩:=gatherAt a.toSetup s a.used a.row a.col cap
  let L:File b:={H with main:=h}
  have t₀:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=H) (ok 0 (by decide)) (ent 0 (by decide)) e₀
  have eq:(after c).line.desk.shelf.N.length+C₀ c=(after c).line.desk.shelf.cols.length:=by
    have:=d.width;have:=d.rows;have:=d.cols;have:=d.split;omega
  have e₁:=difference (h:=L.main) a.toConst a.col a.cuts eq
  have t₁:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=L) (r:=.tj)
    (ok 1 (by decide)) (ent 1 (by decide)) e₁ e₁.fits
  let A:=save L .tj (after c).line.desk.shelf.N.length
  have p:atReg A.env .outer (after c).line.desk.shelf.B.length:=by rw [d.rank];exact a.rank
  have t₂:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.ti)
    (ok 2 (by decide)) (ent 2 (by decide)) (var_read p) p.fit
  let B:=save A .ti (after c).line.desk.shelf.B.length
  obtain ⟨y,q₁,e₃,f₁,keep₁,w⟩:=markAt (ρ:=B.env) ⟨a.one,a.neg,a.space⟩ k a.len a.cuts
    (ownEnv A .ti p.fit) (ownEnv L .tj e₁.fits) a.row cap bound
  have t₃:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=B) (ok 3 (by decide)) (ent 3 (by decide)) e₃
  let D:File b:={B with main:=y}
  have t₄:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.tj)
    (ok 4 (by decide)) (ent 4 (by decide)) (var_read a.root) a.root.fit
  let J:=save D .tj (grand u)
  obtain ⟨z,q₂,e₅,f₂,keep₂,done⟩:=colors (ρ:=J.env) ⟨a.one,a.neg,a.space⟩ w a.len a.cuts
    (ownEnv D .tj a.root.fit) bound
  have t₅:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=J) (ok 5 (by decide)) (ent 5 (by decide)) e₅
  let X:File b:={J with main:=z}
  let U:=save X .blocks r
  let V₁:=save U .old 1
  let V₂:=save V₁ .terms 4
  let Y:=save V₂ .blk 0
  have t₆:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=X) (r:=.blocks)
    (ok 6 (by decide)) (ent 6 (by decide)) (var_read a.stored) a.stored.fit
  have t₇:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=U) (dst:=.old) (z:=1)
    (ok 7 (by decide)) (ent 7 (by decide)) a.one.fit
  have t₈:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=V₁) (dst:=.terms) (z:=4)
    (ok 8 (by decide)) (ent 8 (by decide)) (a.fits (by decide))
  have t₉:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=V₂) (dst:=.blk) (z:=0)
    (ok 9 (by decide)) (ent 9 (by decide)) fits_zero
  refine ⟨Y,_,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.more t₆
    (.more t₇ (.more t₈ (.one t₉))))))))),?_,rfl,keep₀.step (keep₁.step keep₂),done,
    ⟨⟨a.one,a.neg,a.space⟩,ownEnv X .blocks a.stored.fit,a.width,a.clock,
      ownEnv V₂ .blk fits_zero,a.dig,ownEnv U .old a.one.fit,ownEnv V₁ .terms (a.fits (by decide))⟩⟩
  unfold sweepCost;omega

#print axioms sweepAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

