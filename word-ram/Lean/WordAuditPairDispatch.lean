import WordAuditPairSet
import WordAuditPairRelease
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}

def chart (t:Table) (front:List Native.Code) (ret:Nat) (back:List Native.Code):=
  ChartNative.code (sense t) (front++send front.length) ret back

theorem layout (t:Table) (front:List Native.Code) (ret:Nat) (back:List Native.Code)
    (sm:Small b (front.length+24)):Site (chart t front ret back) b front.length (send front.length):=by
  refine ⟨sm,?_⟩
  intro i hi
  unfold chart ChartNative.code
  rw [List.append_assoc]
  exact WordBootCell.embedded _ _ _ i hi

structure Kept (X Y:Tape F):Prop where
  same:∀i,i<7 ∨ i=9 ∨ 26≤i→Y.ix i=X.ix i
  mem:∀i,3≤i→i<X.ix 2→Y.mem i=X.mem i

theorem dispatch (C:Codec F f) (weights:Ix b→Word b)
    (front back:List Native.Code) (c:Const H.env)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N) (δ:ParityPrice.Lex P)
    (buf:Buffer t S N W D U) (cap:N≤64*W*W) (vis:Present H.main N X w k name)
    (ceiling:25<U.ix (StencilPort.header t+1)) (nn:N≤n)
    (pre:Start (chart t front ret back) u (pack ctrl U front.length) n)
    (retOk:ret≤n) (st:front.length+24≤n) (space:Small b (n+price t W)):
    ∃ (y:Ctrl F P) (l:Nat),
      Native.Run C ⟨image b C u,weights⟩ (chart t front ret back)
        (state C H (pack ctrl U front.length)) (.step (state C (save H .hit 0) (jump y ret))) l ∧
      l≤price t W+52*N+2001 ∧ Kept U (tape y) ∧ Buffer t S N W D (tape y) ∧
      (y.index 21≤1) ∧
      (∀i,pick (y.index 21) g₀ i=BoardCalendar.orient (a.shiftBoard δ) k p₀ g₀ i mk) ∧
      Start (chart t front ret back) u (jump y ret) (n+price t W):=by
  let G:=save H .hit 0
  have ready:Const G.env:=⟨c.one,c.neg,c.space⟩
  have sm:Small b (front.length+24):=space.down (by omega)
  obtain ⟨j,q,fee⟩:=issue (C:=C) (I:=⟨image b C u,weights⟩) (X:=U) (ctrl:=ctrl)
    (layout t front ret back sm) c (vis.loaded c a mk pay cab) (vis.loaded ready a mk pay cab)
  obtain ⟨z,_,_⟩:=physical a mk pay cab m high δ
  have hd:=z.row;have hr:=z.col;have hp:=z.incoming;have hg:=z.entry
  let V:=header U (name d₀) (name r₀) (name p₀) (name g₀)
  have first:Start (chart t front ret back) u (pack ctrl V (front.length+24)) n:=
    progress pre st (by exact ⟨by omega,by omega,by omega,by omega⟩)
  have pc:(front++send front.length).length=front.length+24:=by rw [List.length_append];rfl
  rw [←pc] at first
  obtain ⟨y,l,path,cost,tie,fresh,bound,answer,result⟩:=release (x:=pack ctrl V 0) C G weights
    (front++send front.length) back a mk pay cab m high δ (room buf ceiling _ _ _ _) cap
    rfl rfl rfl rfl first retOk space
  rw [pc] at path
  refine ⟨y,_,q.append path,by omega,⟨?_,?_⟩,fresh,bound,answer,result⟩
  · intro i h
    exact (tie.fixed i (by unfold StencilShearScalar.Saved;omega)).trans (stable _ _ _ _ (by omega))
  intro i hi lt
  apply tie.mem _ hi
  change i<V.ix 2
  rw [show V.ix 2=U.ix 2 from stable _ _ _ _ (by decide)]
  exact lt

#print axioms dispatch
end WordAudit.Schur
