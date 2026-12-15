import WordBootArranged
import WordBootBoardAt
import WordBootRosterTop

/-! The fixed image takes an integer-weight ROM to the live release
driver, with no preloaded field, price, roster, or template memory. -/
namespace WordBootArmed
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (Start state)
open WordRAM.FieldCPU.Gauss (Result arena)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal.Loop (links board)
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Seal (kept slot fee)
open WordRAM.Native.Repack.Active (Directory)
open WordRAM.Native.Low32.Salary.Opening (free dirAt)
open WordRelative.Source (Good boot seed)
open WordBootWarmTop (bill)
open WordBootFullWarm (pc0)
open WordBootArranged (first prelude remains)
open WordBootSealRoster (loadCap)
open WordAudit.Foreign.Weave (SafeAt OnHeader cacheCost firstCost)
open WordBootBoardAt (summaryBound Archived)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand span)
open RollCode (pack Tape)
open RollKernel (Recipe)
open PortChart (Job)
open TensorBlocks (Table)
open WordAudit (blockWidth)

set_option maxRecDepth 9500
set_option maxHeartbeats 1850000

def back0 {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) :=
  WordBootPrimeAt.text a.tab (first a.tab)++remains a o resume stop back

def top {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (u : Input F P) :=
  loadCap a.tab (back0 a o resume stop back) u +55+fee u.n+1

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {b f : Nat} {sc : Scalars P} {C : Codec F f}

theorem bootArm {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good a.tab sc u (boot a.tab sc u)) {w : Nat→Int} {W K : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootBasisBudget.oldBound u))
    (codes : Small b (pc0 a.tab+54)) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (9*grand u))
    (mainSpace : Small b K) (mainCap : 3*(2*(u.g*W)+2)≤K)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1)
    (wide : Small b (summaryBound a.tab (first a.tab) (top a o resume stop back u) (physical u.n)+firstCost u))
    (lineRoom : Small b ((links a.tab (board a.tab (prelude a.tab) resume)).length+144))
    (endAt : Small b resume) (exitAt : Small b stop) (headerRoom : Small b (header a.tab+5)) :
    let prog := WordBootArranged.program a o resume stop back
    let bound := summaryBound a.tab (first a.tab) (top a o resume stop back u) (physical u.n)+firstCost u
    ∃ (J : Job F P) (x : Ctrl F P) (H : File b) (Y : Tape F) (τ : State b f) (z : Nat),
      J.u=u ∧
      Run C (rom b C u w) prog (cold C (rom b C u w)) (.step ⟨τ,H⟩) z ∧
      z ≤ bill u+fee u.n+1+(5+(span u+1)*49)+cacheCost (physical u.n)+firstCost u ∧
      Birth.First ok w K H ∧
      Low32.Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u) ∧
      Directory H.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) ∧
      Result a.tab u x b (loadCap a.tab (back0 a o resume stop back) u+55) (seed ok).x.line Y ∧
      kept (directory a.tab u.n) (physical u.n) u Y ∧
      τ.out=[] ∧ τ.pc.val=resume ∧ SafeAt a.tab J τ ∧ Shown C x a.tab (physical u.n) (directory a.tab u.n) Y τ bound ∧
      OnHeader τ Y (directory a.tab u.n) (physical u.n) ∧ Archived τ u (directory a.tab u.n) (physical u.n) ∧
      Start prog u (pack x Y (first a.tab)) (top a o resume stop back u) := by
  let T := a.tab
  let prog := WordBootArranged.program a o resume stop back
  let t := back0 a o resume stop back
  let B := top a o resume stop back u
  have topRoom : Small b B := wide.down (by
    apply Nat.le_trans (Nat.le_add_right _ (cacheCost (physical u.n)))
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  have room : Small b (loadCap T t u+55+fee u.n) := topRoom.down (Nat.le_add_right _ _)
  have code : prog=WordBootSealRoster.code T t := WordBootArranged.install _ _ _ _ _
  obtain ⟨x,H,Y,z,r,c,firstRows,cash,aliases,field,hi,empty,saved,start⟩ := WordBootRosterTop.append
    (C:=C) t legal even large ok bounded correct space codes field price basis mainSpace mainCap safe room
  have nbig : 128≤physical u.n := by
    have h := legal.2.1
    unfold physical
    omega
  have lp : Small b (WordBootPrimeAt.next T (first T)) := wide.down
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
  have L := WordBootArranged.load_line a o resume stop back lp
  have R := WordBootArranged.board_line a o resume stop back lineRoom exitAt
  have ST : Start prog u (pack x Y (first T)) B := by
    rw [code]
    exact start
  have archiveFits : Small b (slot (directory T u.n) (physical u.n)+1) := by
    apply topRoom.down
    apply Nat.le_trans _ (ST.moves.2 (header T+1))
    change slot (directory T u.n) (physical u.n)+1≤Y.ix (header T+1)
    have h : directory T u.n+64*physical u.n≤Y.ix (header T+1) := field.2.2.1
    unfold slot
    omega
  have dirFits : Small b (directory T u.n+16*physical u.n) :=
    field.1.cap.down field.1.hi
  obtain ⟨J,hJ,hdr,reserve⟩ := WordBootBoardAt.job T sc legal even large
  obtain ⟨τ,j,r',bnd,pc,armed,view,head,arc⟩ := WordBootBoardAt.segment (I:=rom b C u w) (C:=C) (H:=H) J hdr reserve
    (by rw [hJ]; exact hi) L R
    (by rw [hJ]; exact ST)
    (by unfold arena PortChart.Job.N; rw [hJ]; exact field.2.1)
    (by unfold arena PortChart.Job.N; rw [hJ]; exact saved)
    (by unfold PortChart.Job.N; rw [hJ]; exact wide)
    headerRoom (by unfold arena PortChart.Job.N; rw [hJ]; exact archiveFits)
    (by unfold arena PortChart.Job.N; rw [hJ]; exact dirFits) endAt
  unfold PortChart.Job.N at bnd
  rw [hJ] at bnd
  change j≤cacheCost (physical u.n)+firstCost u at bnd
  unfold arena PortChart.Job.N at view head arc
  rw [hJ] at view head arc
  have r0 : Run C (rom b C u w) prog (cold C (rom b C u w))
      (.step (state C H (pack x Y (first T)))) z :=
    (congrArg (fun p=>Run C (rom b C u w) p (cold C (rom b C u w))
      (.step (state C H (pack x Y (first T)))) z) code.symm).mp r
  have clear : τ.out=[] := by rw [view.out,empty]; rfl
  exact ⟨J,x,H,Y,τ,z+j,hJ,r0.append r',by omega,firstRows,cash,aliases,field,saved,clear,pc,armed,view,head,arc,ST⟩

#print axioms bootArm
end WordBootArmed
