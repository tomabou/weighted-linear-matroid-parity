import WordFieldReturnHead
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

theorem tuneAt (legal:u.Legal) (front back:List Code) (pc:Small b (front.length+9))
    (a:Control H (Reentry.size c) (Reentry.size c) (N₀ u.n+1) 0 (after c).book.cs.length)
    (tab:TripleTable H V M (Reentry.size c) r w₀ K):
    ∃Y, Run codec I (front++tune++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+10))) 76 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ Knobs Y.env c r w₀:=by

  obtain ⟨Q,pre,MQ,AQ,k⟩:=headAt (codec:=codec) (σ:=σ) (I:=I) legal front back pc a tab
  have cn:=k.toConst
  have cut:=k.cuts
  have d:=sizes c
  have l:=(WordAudit.sizes legal).2.1
  have n:=k.len.small
  have eq:=d.split
  have lm:=d.bound
  have ent (i:Nat) (m:i<10):=WordBootCell.embedded front tune back i m
  have ok (i:Nat) (m:i<10):=pc.down (show front.length+i≤front.length+9 by omega)
  let R:=save Q .outer 64
  let S:=save R .outer u.m
  let U:=save S .blk (after c).line.desk.shelf.rows.length
  let Y:=save U .ti (after c).line.desk.shelf.cols.length
  have t₆:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=Q) (dst:=.outer) (z:=64)
    (ok 6 (by decide)) (ent 6 (by decide)) (cn.fits (by decide))
  have e₇:=rank (h:=R.main) (ρ:=R.env) (u:=u) ⟨cn.one,cn.neg,cn.space⟩
    k.len (ownEnv Q .outer (cn.fits (by decide)))
    k.root d.dim (by omega)
  have t₇:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=R) (r:=.outer)
    (ok 7 (by decide)) (ent 7 (by decide)) e₇ e₇.fits
  have d₁:=d.rows
  have d₂:=d.cols
  have e₈:=addAt (ρ:=S.env) (h:=S.main) (s:=.outer) (t:=.inner)
    (m:=u.m) (n:=C₀ c) (ownEnv R .outer e₇.fits) cut d.rows.symm (n.down (by omega))
  have t₈:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=S) (r:=.blk)
    (ok 8 (by decide)) (ent 8 (by decide)) e₈ e₈.fits
  have e₉:=difference (ρ:=U.env) (h:=U.main) (s:=.old) (t:=.blk)
    (m:=T₀ c) (n:=(after c).line.desk.shelf.rows.length) (d:=(after c).line.desk.shelf.cols.length)
    ⟨cn.one,cn.neg,cn.space⟩ k.used (ownEnv S .blk e₈.fits) (by omega)
  have t₉:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=U) (r:=.ti)
    (ok 9 (by decide)) (ent 9 (by decide)) e₉ e₉.fits

  have last:Run codec I (front++tune++back) (atPC σ Q (front.length+6))
      (.step (atPC σ Y (front.length+10))) 32:=.more t₆ (.more t₇ (.more t₈ (.one t₉)))
  exact ⟨Y,pre.append last,MQ,AQ,
    ⟨⟨⟨cn.one,cn.neg,cn.space⟩,k.len,k.root,k.num,k.room⟩,
      k.used,ownEnv S .blk e₈.fits,ownEnv U .ti e₉.fits,
      k.stored,k.width,cut,ownEnv R .outer e₇.fits,k.clock,k.dig⟩⟩
#print axioms tuneAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

