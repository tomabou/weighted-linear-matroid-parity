import PortAtlasShield
import PortAtlasInit
import PortRoleRebuild
import PortScanSentinel
/-! Re-paint sentinels on each re-entry, before building fresh resident
trees, even if a previous scan left indeterminate sending registers. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}

structure Kept (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) :
    Prop extends Protected t D.u R x y where
  tape : ∀ i,base t D≤i → i<R → y.index i=x.index i

theorem Kept.chain (h : Kept t D R x y) (g : Kept t D R y z) : Kept t D R x z :=
  ⟨h.toProtected.trans g.toProtected,fun i lo hi=>(g.tape i lo hi).trans (h.tape _ lo hi)⟩

theorem baseLo (t : Table) (D : Job F P) (wide : 128≤header t) :
    128≤output t D.u ∧ 128≤base t D ∧ roles t D.u≤base t D ∧ base t D<vault t D.u := by
  have := PortScanArena.below t D.u
  have c := PortScanArena.order t D.u
  have nn := D.positive
  unfold output roles base Job.N vault
  unfold physical at c
  omega

theorem repaint (h : Plan t D R a x) (wide : 128≤header t) :
    ∃ y, Runs D.sc D.u PortLanePrefixSeal.program x y 28 ∧ Sealed y ∧
      Kept t D R x y ∧ Plan t D R a y := by
  obtain ⟨y,run,live,fix,mem,val,res⟩ := PortLanePrefixSeal.run (sc:=D.sc) (u:=D.u) (x:=x)
  have lo := baseLo t D wide
  have g : Protected t D.u R x y :=
    ⟨fun i m _ _=>fix i (by omega),fun _ _=>congrFun mem _,fun _ _ _=>congrFun val _,res⟩
  have m := g.mask h.arena
  have span := h.span wide
  refine ⟨y,run,live,⟨g,fun _ l _=>fix _ (by omega)⟩,
    g.arena h.arena,m.space h.space ((g.strong h.arena.above).2.1.trans h.space.dim),
    (fix 1 (by decide)).trans h.dim,m.encoded h.sides,h.layout,?_,h.payload.small,?_⟩
  · intro i hi
    rw [fix _ (by unfold PortRole.bank;omega)]
    exact h.words i hi
  intro i hi
  unfold Item
  rw [fix _ (by unfold ptr;omega),fix _ (by unfold ptr;omega),val]
  exact h.payload.read i hi

def repaintBuild (t : Table) := PortLanePrefixSeal.program ;;ₚ rebuild t

theorem build (h : Plan t D (x.index 2) prior.desk y) (m : Memory t D y) (wide : 128≤header t) :
    ∃ z trees, Runs D.sc D.u (repaintBuild t) y z (28+20*D.N*packet t D.u.n) ∧
      Ready prior z trees ∧ Sealed z ∧ Kept t D (x.index 2) y z := by
  obtain ⟨v,r,e,s,p⟩ := repaint h wide
  obtain ⟨z,tr,k,f,b,w,j⟩ := p.rebuildRun wide
  have saved := f.protect wide
  have pay := s.toProtected.trans saved
  have lo := h.span wide
  have before := baseLo t D wide
  refine ⟨z,tr,r.seq k,⟨pay.arena h.arena,m.protect h.arena pay,b,w,j⟩,?_,pay,?_⟩
  · intro i l u
    rw [f.keep i (by omega) (by omega) (by omega)]
    exact e i l u
  intro i l u
  rw [f.keep i (by omega) (by omega) (by omega)]
  exact s.tape i l u

#print axioms build
end PortAtlas
