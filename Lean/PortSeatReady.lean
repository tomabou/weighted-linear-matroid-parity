import PortSeatTransit
/-! Two physical re-entry passes. A compact card stream determines owners, dormant tags and role words without an active-role oracle. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortGauge.Reroll (control)
open PortRefresh (Prices Plan)

def program (t : Table) := (((boot t ;;ₚ setup t) ;;ₚ walk) ;;ₚ setup t) ;;ₚ badges

def fee (N : Nat) := 51*N*N+2202*N+413

theorem feeEq (N : Nat) :
    cost N+924*N+153+(551*N+102)+(N*(31*N+28)+1)+(551*N+102)+(N*(16*N+39)+1)=fee N := by
  unfold cost fee
  simp only [Nat.mul_add,←Nat.mul_assoc, Nat.mul_comm N 4,Nat.mul_comm N 31,
    Nat.mul_comm N 16,Nat.mul_comm N 39,Nat.mul_comm N 28,Nat.mul_comm N 8]
  simp only [Nat.mul_assoc]
  omega

theorem run (sc : Scalars P) (h : Rank t u p₀ x g)
    (sp : Space t u x) (ar : Arena t u R x) (wide : 128≤header t)
    (gap : control t u.n+17≤R)
    (vault : Vault sc u g w) (rank : ∀k∈w.cs,grand u+k<physical u.n)
    (cards : Faces u.n R x w routes p₀.B w.cs.reverse)
    (finish : p₀.E=p₀.B+7*w.cs.length) (origin : Lex P)
    (prices : Prices t u x (desk u g w origin routes)) :
    ∃y,Runs sc u (program t) x y (fee (physical u.n)) ∧
      Pass t u R x y ∧
      Plan t u R y (PortRoster.initial g.rows g.cols) (desk u g w origin routes) ∧
      Tagged (mark u.n R) (physical u.n) y (marker u w) := by
  have lo : 128≤R := by rw [PortGauge.Reroll.controlEq] at gap;omega
  have fit:=Fits.ofVault vault rank lo h.bounded
  have small : w.cs.length≤physical u.n := by
    have bound (k : Nat) (m : k∈w.cs) : k<physical u.n := by have := rank k m;omega
    rw [←(PortBitmap.perm vault.unique bound).length_eq]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range];exact Nat.le_refl _)
  obtain ⟨v,p,a,e,q⟩:=startRun sc h sp ar wide
  obtain ⟨z,p₁,a₁,c,b,d⟩:=resume sc h sp ar gap fit cards finish a (q w routes)
  obtain ⟨y,p₂,a₂,d₂⟩:=walkRun sc c b fit (fun _ m=>List.mem_reverse.mp m) d
  rw [List.reverse_reverse,List.append_nil] at d₂
  rw [List.length_reverse] at p₂
  obtain ⟨j,p₃,a₃,c₃,b₃,d₃⟩:=resume sc h sp ar gap fit cards finish (a.alter (a₁.trans a₂)) d₂
  obtain ⟨o,p₄,a₄,dir,tags,roles⟩:=badgesAll sc c₃ b₃ fit vault sp.even h.bounded d₃ origin
  have m:=((a₁.trans a₂).trans a₃).trans a₄
  have pass:=a.alter m
  obtain ⟨_,ar',_⟩:=a.space ar sp
  obtain ⟨r,s,u₁⟩:=pass.space ar sp
  refine ⟨o,((((p.seq p₁).seq p₂).seq p₃).seq p₄).mono ?_,pass,
    ⟨s,r,u₁.trans h.size,dir,m.encoded ar' e,PortRoster.full _ ?_,h.clear,h.bounded,roles,?_⟩,tags⟩
  · have bnd := Nat.mul_le_mul_right (31*physical u.n+28) small
    have bnd' := Nat.mul_le_mul_right (16*physical u.n+39) small
    rw [←feeEq]
    omega
  · intro i l j'
    exact (List.nodup_append.mp h.clear).2.2 i l i j' rfl
  intro i l
  rw [PortDeadlineMerge.key,pass.val]
  exact prices i l
#print axioms feeEq
#print axioms run

end PortSeat
