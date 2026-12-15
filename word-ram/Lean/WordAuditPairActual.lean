import WordAuditPairSite
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 150000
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


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} {M:Nat→Nat}


theorem resume {Y:File b} {fee:Nat}
    (path:passage C I (lower b C (jump y pc)) prog pc 0 11 H Y fee):
    Native.Run C I prog (state C H (jump y pc)) (.step (state C Y (jump y (pc+11)))) fee:=path

theorem forward (d:Start prog u (jump y pc) n) (h:pc+11≤n):
    Start prog u (jump y (pc+11)) n:=
  ⟨⟨h,d.moves.2⟩,d.prog,d.rows,d.pairs,d.columns⟩

theorem actual (C:Codec F f) (weights:Ix b→Word b)
    (front back:List Native.Code) (c:Const H.env)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N)
    (buf:Buffer t S N W D U) (cap:N≤64*W*W) (vis:Present H.main N X w k name)
    (ceiling:25<U.ix (StencilPort.header t+1))
    (pre:Start (onBoard t front back) u (pack ctrl U front.length) n)
    (stop:(resumeAt t front.length)+11≤n) (space:Small b (n+price t W))
    (answer:get H.main .gram 8 10 (w.tip k)=j)
    (same:l.desk=X.desk)
    (orientation:BoardCalendar.orient (a.shiftBoard δ) k p₀ g₀ j mk=(e,p))
    (track:Chrono.tracks H.main 0 N M)
    (covered:∀i,X.desk.s.g.role i=.plus→Chrono.Seen M N (X.desk.s.g.block i+1))
    (physical:Chrono.Trail.Narrow H.main q l.offset)
    (bound:w.stalk k<N) (len:q.units.length≤N)
    (cash:Station.Cascade (l.before (a.shiftBoard δ) δ) (a.shiftBoard δ)
      k g₀ p₀ mk sc δ q pool e p xs cells G t' d' out):
    let Z:=((l.before (a.shiftBoard δ) δ).openArm (a.shiftBoard δ) k mk δ q pool p₀ p xs).shade cells
    ∃ (y:Ctrl F P) (Y:File b) (fee:Nat),
      Native.Run C ⟨image b C u,weights⟩ (onBoard t front back)
        (state C H (pack ctrl U front.length)) (.step (state C Y (jump y ((resumeAt t front.length)+11)))) fee ∧
      fee≤price t W+943*N+6106 ∧ Kept U (tape y) ∧ Buffer t S N W D (tape y) ∧
      Start (onBoard t front back) u (jump y ((resumeAt t front.length)+11)) (n+price t W) ∧
      Chrono.Tint.Entry.Delta H.main Y.main ∧ Y.aux=H.aux ∧ Const Y.env ∧
      Chrono.Relay.Live Y.main N Z.desk.s ∧ Wired Y.main Z.desk.s:=by
  have nn:N≤n:=by
    have l:U.ix 1≤n:=pre.moves.2 1
    rw [buf.live.factors.dim] at l;exact l
  obtain ⟨y,l₀,first,cost,fresh,keep,_,right,done⟩:=dispatch C weights front (finish 1++back)
    (ret:=(resumeAt t front.length)) c a mk pay cab m high δ buf cap vis ceiling nn pre (by omega) (by unfold resumeAt at stop;omega) space
  let σ:=lower b C (jump y (resumeAt t front.length))
  let V:=save H .hit 0
  have ready:Const V.env:=⟨c.one,c.neg,c.space⟩
  have atIx (i:Nat) (si:Small b i):index σ i=y.index i:=by
    have low:Small b (y.index i):=space.down (done.moves.2 i)
    simp only [index,σ,lower,jump,idx_eq si,idx_eq low]
  have hw:index σ 1=N:=(atIx 1 (c.space.down (by decide))).trans keep.live.factors.dim
  have hv:=atIx 21 (c.space.down (by decide))
  have L:=finishLines t front back (space.down (by omega))
  obtain ⟨Y,q₁,path,fee,fr,aux,ok,live,wire⟩:=runFinish (C:=C) (I:=⟨image b C u,weights⟩)
    (H:=V) L a mk pay ready hw hv vis answer same ((right j).trans orientation)
    track covered physical bound len cash
  have after:=resume (y:=y) path
  have cost₁:l₀+q₁≤price t W+943*N+6106:=by omega
  have started:=forward (y:=y) (pc:=resumeAt t front.length) done
    (Nat.le_trans stop (Nat.le_add_right _ _))
  change Native.Run _ _ (onBoard t front back) _ _ _ at first
  refine ⟨y,Y,l₀+q₁,?_,cost₁,fresh,keep,started,fr,aux,ok,live,wire⟩
  exact first.append after

#print axioms actual
end WordAudit.Schur
