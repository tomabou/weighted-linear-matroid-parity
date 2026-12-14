import PortAtlasCurtain
/-! Literal transfer from bank rebuild into initialized cold heap,
with all original record words stable across every preparation pass. -/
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


theorem seed (h : Ready prior y trees) (wide : 128≤header t) (sealed : Sealed y) :
    ∃ z, Runs D.sc D.u (plant ;;ₚ pad) y z (123*D.N) ∧
      Padded prior z trees ∧ Sealed z ∧ Kept t D (x.index 2) y z := by
  obtain ⟨m,r,f,a⟩ := run h wide
  obtain ⟨z,s,g,b⟩ := a.padRun wide
  have lo := (ready h).low
  have low : 128≤floor D.u.n (x.index 2) := by have := D.positive;unfold floor;omega
  have q : floor D.u.n (x.index 2)≤(zone prior).Q := Nat.le_add_right _ _
  have stable (i) (l : 100≤i) (u : i<floor D.u.n (x.index 2)) : z.index i=y.index i :=
    (g.keep i (.inr (by omega)) (.inl (by omega))).trans (f.lock lo i (by omega))
  refine ⟨z,(r.seq s).mono (by omega),b,fun i l u=>(stable i l (by omega)).trans (sealed i l u),
    (f.protectedAt (u:=D.u) wide).trans (filledProtect (prior:=prior) g wide),?_⟩
  have := baseLo t D wide
  exact fun _ l u=>stable _ (by omega) (by unfold floor;omega)

theorem registers (D : Job F P) (R : Nat) (wide : 128≤header t)
    (g : ∀ i, i<58 ∨ 97≤i → z.index i=y.index i)
    (val : z.value=y.value) (mem : z.field=y.field) (res : z.result=y.result) :
    Kept t D R y z := by
  have := baseLo t D wide
  exact ⟨⟨fun _ a _ _=>g _ (by omega),fun _ _=>congrFun mem _,fun _ _ _=>congrFun val _,res⟩,
    fun _ l _=>g _ (by omega)⟩

def install (t : Table) := ((plant ;;ₚ pad) ;;ₚ PortSeedCursor.goto) ;;ₚ PortLaneColdFloor.program t

theorem place (h : Ready prior y trees) (wide : 128≤header t) (sealed : Sealed y) :
    ∃ z, Runs D.sc D.u (install t) y z (738*D.N+81) ∧
      Init (2*D.N) prior z trees ∧ Kept t D (x.index 2) y z := by
  obtain ⟨v,a₁,h₁,protectedBand,keep⟩ := seed h wide sealed
  have dim : v.index 1=physical D.u.n := h₁.chart.buffer.live.factors.dim
  obtain ⟨w,a₂,loc,g,val,mem,res⟩ := PortSeedCursor.stride D.sc (u:=D.u) dim h₁.heap.high
  have v₁ : Prepared prior w trees := by
    refine ⟨?_,?_,loc⟩
    · exact h₁.paddedNext wide (fun i h=>g i (by omega) (by omega))
        (g 70 (by decide) (by decide)) (g 80 (by decide) (by decide))
        (g 82 (by decide) (by decide)) val mem res
    exact fun i l r=>(g i (by omega) (by omega)).trans (protectedBand i l r)
  obtain ⟨z,a₃,m,b,c,d,f,r,s,q⟩ := initialise v₁ wide (Nat.le_refl _)
  refine ⟨z,((a₁.seq a₂).seq a₃).mono ?_,⟨m,b,c,d⟩,?_
    ⟩
  · change 123*D.N+(491*D.N+5)+(PortScanMeta.fee D.N+4*D.N+40)≤_
    unfold PortScanMeta.fee
    omega
  exact (keep.chain (registers _ _ wide (fun _ hl=>g _ (by omega) (by omega)) val mem res)).chain
    (registers _ _ wide (fun _ hl=>f _ (by omega) (by omega)) r s q)

#print axioms place
end PortAtlas
