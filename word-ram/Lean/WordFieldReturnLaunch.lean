import WordFieldReturnSweep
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

theorem resumed {Y:File b} (s:Restarted c H r w₀ K V M)
    (fr:Clear H.main Y.main) (aux:Y.aux=H.aux) (a:Returned Y.env c r w₀):
    Restarted c Y r w₀ K V M:=by
  have tab:=s.reset.store
  have tag:=s.reset.tags
  have g:=fr.gr 13 (a.space.down (by decide)) (by decide) (by decide) (by decide)
  refine ⟨⟨a.wall,a.blk,a.dig,a.toConst⟩,⟨⟨a.br,a.bw,aux.symm ▸ tab.aux,?_,tab.norm,tab.size⟩,
    ⟨tag.slots,?_,?_,?_⟩,aux.symm ▸ s.reset.aux⟩,a.counter,a.terms,
    ⟨s.dir.zero,s.dir.addr,fun _ m=>(g _ _ (.inl (by decide))).trans (s.dir.row _ m),s.dir.bound⟩,
    (g _ _ (.inl (by decide))).trans s.pin,s.focus,s.zero,s.prices⟩
  · intro i m
    unfold get;rw [fr.other .digit (by decide)]
    exact tab.main i m
  · intro j l h
    unfold get;rw [fr.other .label (by decide)]
    exact tag.flags _ l h
  · intro i l h;omega
  intro i l h;omega

def program : List Code:=Centers.initial 19++tune++sweep
def cost (c:Cursor sc u):=35+76+sweepCost (N₀ u.n) (C₀ c) (T₀ c)

theorem launch (front back:List Code) (pc:Small b (front.length+24))
    (legal:u.Legal) (idx:index σ 19=N₀ u.n)
    (room:Small b (2000*grand u+10))
    (s:Restarted c H r w₀ K V M)
    (chart:Chart (after c) H.main (N₀ u.n+1))
    (record:Chrono.Record.Data H.main (N₀ u.n) (after c)):
    ∃Y q, Run codec I (front++program++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+25))) q ∧ q≤cost c ∧
      Restarted c Y r w₀ K V M ∧ Y.aux=H.aux ∧ Clear H.main Y.main ∧ Output Y.main (N₀ u.n) c:=by
  have d:=sizes c
  have sz:=WordAudit.sizes legal
  have bound:=d.bound
  have pair:=d.split
  have n:=total c
  have live:0<(axes (after c)).length:=by omega
  have cap:Small b (2*(N₀ u.n+1)+2*(after c).book.cs.length):=room.down (by rw [cs];omega)
  obtain ⟨B,r₀,a,m₀,u₀,tab⟩:=Centers.initializeAt (C:=codec) (I:=I) (σ:=σ) front
    (tune++sweep++back) 19 (pc.down (by omega)) (congrArg Nat.succ idx) chart live s.env cap
  let f:=front++Centers.initial 19
  have l:f.length=front.length+5:=by unfold f;rw [List.length_append];rfl
  obtain ⟨D,r₁,m₁,u₁,k⟩:=tuneAt (codec:=codec) (I:=I) (σ:=σ) legal f (sweep++back)
    (pc.down (by rw [l];omega)) a (tab _ _ _ _ _ s.reset.store)
  let g:=f++tune
  have l':g.length=front.length+15:=by unfold g;rw [List.length_append,l];rfl
  have keep:D.main=H.main:=m₁.trans m₀
  have data:Trace D.main (N₀ u.n) c:=by rw [keep];exact ⟨chart,record⟩
  obtain ⟨Y,q,r₂,fee,u₂,frames,out,done⟩:=sweepAt (codec:=codec) (I:=I) (σ:=σ) legal g back
    (pc.down (by rw [l'])) k data (room.down (by omega))
  have aux:Y.aux=H.aux:=u₂.trans (u₁.trans u₀)
  rw [keep] at frames
  rw [l] at r₁;rw [l'] at r₂
  simp only [g,f,program,List.append_assoc] at r₀ r₁ r₂ ⊢
  exact ⟨Y,_,(r₀.append r₁).append r₂,Nat.add_le_add (Nat.le_refl _) fee,
    resumed s frames aux done,aux,frames,out⟩

#print axioms launch

end Tint.Return
end WordRAM.Native.Low32.Chrono

