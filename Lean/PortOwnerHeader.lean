import PortOwnerHome
/-! One common fixed header for the cold walk, post-fold push and winning pop. Both cap and disclosure slots are recovered by literal address arithmetic. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

open PortGauge.Trim.Yard.Files (links priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Ready)
variable {f past : Nat→Nat} {s₀ : FiveStore.Store F} {r₀ : PortRoster.Roster}

def headerCmd (t : Table) := (((PortRole.recover t ;;ₚ runUp 27 36 1 297) ;;ₚ
    runUp 35 36 1 298) ;;ₚ block [.get 30 35,.inc 35,.get 25 35,.inc 35,.get 26 35,.get 27 27]) ;;ₚ
    runUp 24 30 1 8

structure Heads (x : Ctrl F P) (R V N d : Nat) : Prop where
  src : x.index 24=links V N 0
  dst : x.index 25=links V N d
  tab : x.index 26=atlas V N
  win : x.index 27=x.index (zeroCell R N)

theorem moveBase {x y : Ctrl F P} (p : PortOwnerView.Base x N R V) (hi : 49≤index R N)
    (lo : 49≤V) (g : Untouched x y 10 48) : PortOwnerView.Base y N R V :=
  ⟨(g.same _ (by omega)).trans p.start,
    fun i m=>(g.same _ (by unfold atlas;omega)).trans (p.rows i m)⟩

theorem headerRun (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past)
    (b : PortOwnerView.Base x (physical u.n) R (vault u.n R)) :
    ∃y,Runs sc u (headerCmd t) x y (1300*physical u.n) ∧ Untouched x y 10 48 ∧
      Heads y R (vault u.n R) (physical u.n) w.cs.length := by
  have pos:=a.bank.space.nonzero
  obtain ⟨v,p,e,c,_⟩:=PortRole.recoverRun sc a.plan.space
  obtain ⟨r,q,k⟩:=runUpRun sc u v 27 36 1 297 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  obtain ⟨s,g,f₀⟩:=runUpRun sc u r 35 36 1 298 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  have same (i : Nat) (h : i<10 ∨ 48<i) : s.index i=x.index i :=
    (f₀.kept _ (by omega) (by omega)).trans ((k.kept _ (by omega) (by omega)).trans (e.same _ (by omega)))
  have zero : s.index 27=zeroCell R (physical u.n) := by
    rw [f₀.kept _ (by decide) (by decide),k.out,e.same 1 (by decide),a.plan.size,c,
      a.plan.arena.first,Nat.mul_comm _ 297];rfl
  have reg : s.index 35=rootCell R (physical u.n) := by
    rw [f₀.out,k.kept _ (by decide) (by decide),k.kept _ (by decide) (by decide),
      e.same 1 (by decide),a.plan.size,c,a.plan.arena.first,Nat.mul_comm _ 298];rfl
  let z := after sc s [.get 30 35,.inc 35,.get 25 35,.inc 35,.get 26 35,.get 27 27]
  have h : Runs sc u (block [.get 30 35,.inc 35,.get 25 35,.inc 35,.get 26 35,.get 27 27]) s z 6 :=
    straight sc u s _
  have keep (i : Nat) (hi : i<10 ∨ 48<i) : z.index i=x.index i := by
    unfold z
    simp only [after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact same i hi
  obtain ⟨y,r₁,m⟩:=runUpRun sc u z 24 30 1 8 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  have save (i : Nat) (hi : i<10 ∨ 48<i) : y.index i=x.index i :=
    (m.kept _ (by omega) (by omega)).trans (keep i hi)
  rw [keep _ (by decide),a.plan.size] at r₁
  rw [k.kept _ (by decide) (by decide),e.same 1 (by decide),a.plan.size] at g
  rw [e.same 1 (by decide),a.plan.size] at q
  refine ⟨y,((((p.seq q).seq g).seq h).seq r₁).mono (by unfold PortScanMeta.fee;omega),
    ⟨save,m.field.trans (f₀.field.trans (k.field.trans e.field)),m.val.trans (f₀.val.trans (k.val.trans e.val)),
      m.res.trans (f₀.res.trans (k.res.trans e.res))⟩,?_,?_,?_,?_⟩
  · have left : z.index 30=vault u.n R := by
      change s.index (s.index 35)=_
      rw [reg,same _ (by unfold rootCell;omega),a.reg.base]
    rw [m.out,left,keep 1 (by decide),a.plan.size,Nat.mul_comm _ 8];rfl
  · rw [m.kept _ (by decide) (by decide)]
    simp only [z,after,act,set_eq,set_ne _ _ (show 25≠27 by decide),set_ne _ _ (show 25≠26 by decide),
      set_ne _ _ (show 25≠35 by decide),set_ne _ _ (show 35≠30 by decide),reg]
    rw [set_ne _ _ (by unfold rootCell;omega),set_ne _ _ (by unfold rootCell;omega),
      same _ (by unfold rootCell;omega),a.reg.endAt];rfl
  · rw [m.kept _ (by decide) (by decide)]
    simp only [z,after,act,set_eq,set_ne _ _ (show 26≠27 by decide),set_ne _ _ (show 35≠25 by decide),
      set_ne _ _ (show 35≠30 by decide),reg]
    repeat rw [set_ne _ _ (by unfold rootCell;omega)]
    rw [same _ (by unfold rootCell;omega)]
    exact b.start
  rw [m.kept _ (by decide) (by decide),save _ (by unfold zeroCell;omega)]
  simp only [z,after,act,set_eq,set_ne _ _ (show 27≠26 by decide),set_ne _ _ (show 27≠25 by decide),
    set_ne _ _ (show 27≠30 by decide),set_ne _ _ (show 27≠35 by decide),zero]
  repeat rw [set_ne _ _ (by unfold zeroCell;omega)]
  rw [same _ (by unfold zeroCell;omega)]

#print axioms headerRun
end Machine

end PortOwnerView

