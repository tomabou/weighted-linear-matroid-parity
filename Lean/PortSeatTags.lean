import PortSeatPlace
/-! Total physical bud read-back for all owners, including owners whose previous card has become interior. -/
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
def badges := loop (.le 12 10) place

theorem badgesRun (sc : Scalars P) (c : Control u R B (B+7*xs.length) x)
    (a : Faces u.n R x w routes B xs) (h : Fits u R w) (sub : xs⊆w.cs)
    (vault : Vault sc u g w) (even : u.m%2=0)
    (q : Directory (mark u.n R) (physical u.n) x (desk u g w origin routes).s) :
    ∃y,Runs sc u badges x y (xs.length*(16*physical u.n+39)+1) ∧
      TagFrame u.n R x y ∧
      ∀j<physical u.n,y.index (tagsAt u.n R+j)=
        if grand u≤j ∧ j-grand u∈xs then encode (marker u w j) else x.index (tagsAt u.n R+j) := by
  induction xs generalizing x B with
  | nil =>
    have eq : test x (.le 12 10) := by rw [test,c.stop,c.here,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u eq place).mono (by omega),Keep.refl _ _ _ _ _,fun _ _=>by simp⟩
  | cons k xs ih =>
    have go : ¬test x (.le 12 10) := by rw [test,c.stop,c.here,List.length_cons];omega
    obtain ⟨v,e,b,f,j⟩:=placeRun sc c a.1 h (sub List.mem_cons_self) vault even q
    rw [List.length_cons,show B+7*(xs.length+1)=B+7+7*xs.length by omega] at b
    obtain ⟨y,q₁,d,ind⟩:=ih b (a.2.move (h.high (tagAlter f))) (fun _ l=>sub (List.mem_cons_of_mem _ l))
      (tagDirectory f h.room q)
    refine ⟨y,(Runs.again go e q₁).mono ?_,f.trans d,?_⟩
    · rw [List.length_cons,Nat.succ_mul xs.length];omega
    intro i l
    rw [ind i l,j i l]
    simp only [List.mem_cons]
    grind only

theorem tagSame (f : TagFrame n R x y) (lo : 128≤R) : PortRole.Same n R x y := by
  intro i l _
  unfold bank at l
  exact f.same _ (by omega) (by unfold tagsAt tagBank mark;omega)

theorem badgesAll (sc : Scalars P) (c : Control u R B (B+7*w.cs.reverse.length) x)
    (a : Faces u.n R x w routes B w.cs.reverse) (h : Fits u R w)
    (vault : Vault sc u g w) (even : u.m%2=0) (bound : ∀i∈g.axes,i<physical u.n)
    (q : Snapshot u R x g w routes w.cs) (origin : Lex P) :
    ∃y,Runs sc u badges x y (w.cs.length*(16*physical u.n+39)+1) ∧
      Alter u.n R x y ∧
      Directory (mark u.n R) (physical u.n) y (desk u g w origin routes).s ∧
      Tagged (mark u.n R) (physical u.n) y (marker u w) ∧
      Words u.n R y (desk u g w origin routes) := by
  have dir := q.directory h.bound origin
  obtain ⟨y,t,f,d⟩:=badgesRun sc c a h (fun _ m=>List.mem_reverse.mp m) vault even dir
  rw [List.length_reverse] at t
  refine ⟨y,t,tagAlter f,tagDirectory f h.room dir,?_,
    (q.words vault even bound origin).copy (tagSame f h.room) bound⟩
  intro j l
  rw [d j l]
  split
  · rfl
  next m =>
    have off : marker u w j=none := by
      cases o : marker u w j with
      | none => rfl
      | some i =>
        obtain ⟨k,top,eq,_⟩:=PortChart.Exit.Reopen.markerAt vault o
        exact False.elim (m ⟨by omega,List.mem_reverse.mpr ((show j-grand u=k by omega).symm ▸ top.1)⟩)
    rw [off]
    exact q.empty _ l
#print axioms badgesRun
#print axioms tagSame
#print axioms badgesAll

end PortSeat
