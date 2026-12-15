import WordAuditPairEntry
import WordAuditPairWidth
import WordAuditPairCascade
import WordAuditBeacon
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
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


variable {s : Log F P} {B : RebuildLive.State F (ParityPrice.Lex P)} {mk : k∈B.w.keys}
  {δ : ParityPrice.Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)


open Flat.Freeze (passage setReg)
open Probe (Lines)
variable {pc:Nat} {T₀:File b}
structure Primed (ρ:Env b) (N d e r p:Nat):Prop extends Const ρ where
  wide:atReg ρ .terms N
  old:atReg ρ .ti d
  turn:atReg ρ .tj p
  first:atReg ρ .seen e
  father:atReg ρ .blk r

def applyPair:List Code:=
  [.execute false Relay.shift,
    .compute false .width (.reg .tj),
    .compute false .ti (.reg .seen),
    .compute false .tj (.reg .blk),
    .execute false path]

theorem advancePrev (a:Primed file.env N d e r p)
    (L:Lines b pc applyPair prog) (m:tracks file.main 0 N f)
    (live:Relay.Live file.main N G)
    (covered:∀i,G.g.role i=.plus→Seen f N (G.g.block i+1)):
    ∃Y,passage codec I σ prog pc 0 4 file Y (14+149*N) ∧
      Frame file.main Y.main 8 4 ∧ Y.aux=file.aux ∧ Trail.Args Y.env N e r p ∧
      Relay.Table Y.main ∧ Used N G d p (parent Y.main):=by
  obtain ⟨u,run,fr,t,w⟩:=Relay.redirect a.toConst m live.toTable a.wide a.old a.turn
  have side:Used N G d p (parent u):=by
    intro i h₀
    obtain ⟨j,m,e⟩:=covered i h₀
    have now:Relay.result d p f N (G.g.block i+1) (parent file.main (G.g.block i)) =
        Book.reroute d p (parent file.main (G.g.block i)):=by
      have mem:(G.g.block i+1)∈(List.range N).map f:=
        List.mem_map.mpr ⟨j,List.mem_range.mpr m,e⟩
      simp only [Relay.result,List.contains_iff_mem.mpr mem,ite_true]
    exact (w _ (live.room i h₀)).trans (now.trans (congrArg _ (live.valid i h₀)))
  let A:File b:={file with main:=u}
  let B:=setReg A .width p
  let C:=setReg B .ti e
  let Y:=setReg C .tj r
  have step₁:passage codec I σ prog pc 0 1 file A (4+N*149+1):=
    Flat.Shuttle.pass (op:=.execute false Relay.shift) L ⟨by decide,rfl⟩ (.execute run)
  have step₂:passage codec I σ prog pc 1 2 A B 3:=
    Flat.Shuttle.pass (op:=.compute false .width (.reg .tj)) L ⟨by decide,rfl⟩
      (.compute (var_read a.turn) a.turn.fit)
  have step₃:passage codec I σ prog pc 2 3 B C 3:=
    Flat.Shuttle.pass (op:=.compute false .ti (.reg .seen)) L ⟨by decide,rfl⟩
      (.compute (var_read (show atReg B.env .seen e from a.first)) a.first.fit)
  have step₄:passage codec I σ prog pc 3 4 C Y 3:=
    Flat.Shuttle.pass (op:=.compute false .tj (.reg .blk)) L ⟨by decide,rfl⟩
      (.compute (var_read (show atReg C.env .blk r from a.father)) a.father.fit)
  rw [show 14+149*N=4+N*149+1+3+3+3 by omega]
  have stop:atReg B.env .width p:=one_bound a.turn.small
  have start:atReg C.env .ti e:=one_bound a.first.small
  exact ⟨Y,((step₁.andThen step₂).andThen step₃).andThen step₄,fr,rfl,⟨⟨a.one,a.neg,a.space⟩,start,one_bound a.father.small,stop,a.wide⟩,t,side⟩

#print axioms advancePrev
end Entry
end Tint
end WordRAM.Native.Low32.Chrono
