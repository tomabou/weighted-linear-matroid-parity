import PortSeatPilot
/-! Chronological owner and role replay. A later mask wins at every nested point. -/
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
open PortChart.Replay (many manyRun)
variable {ks : List Nat}

theorem Screen.alter (h : Screen u R x y w routes k) : Alter u.n R x y := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro i l b
  exact h.keep _ l (fun _ s=>by have := b.1; unfold slot;omega) b.2

theorem Screen.next (h : Screen u R x y w routes k)
    (low : 128≤R) (q : Snapshot u R x g w routes ks) :
    Snapshot u R y g w routes (k::ks) := by
  have high (i : Nat) (lo : mark u.n R + 2*physical u.n≤i) (hi : i<bank u.n R) :=
    h.keep _ (by unfold mark at lo;omega) (fun _ _=>by unfold slot;omega) (.inl hi)
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i l
    rw [h.addr i l,q.addr _ l,labelStep]
    split <;> rfl
  · intro i l
    have full:=h.keep (slot (mark u.n R) i+1) (by unfold slot mark;omega)
      (by intros;unfold slot;omega) (by unfold bank slot mark;omega)
    exact full.trans (q.name _ l)
  · intro j l
    exact (high _ (by unfold owner;omega) (by unfold owner mark bank;omega)).trans (q.links.prev _ l)
  · intro j l
    exact (high _ (by unfold owner;omega) (by unfold owner mark bank;omega)).trans (q.links.gate _ l)
  · intro j l
    exact (high _ (by unfold owner;omega) (by unfold owner mark bank;omega)).trans (q.links.name _ l)
  · intro i l
    rw [h.role i l,q.data _ l,colorStep]
  intro j l
  exact (high _ (by unfold tagBank;omega) (by unfold tagBank mark bank;omega)).trans (q.empty _ l)

theorem Control.advance (sc : Scalars P) (c : Control u R B E x) :
    ∃y,Runs sc u (many 10 7) x y 7 ∧ Control u R (B+7) E y ∧
      (∀j,j≠10→y.index j=x.index j) ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  exact ⟨_,manyRun sc u x 10 7,⟨c.dim,by rw [set_eq,c.here],c.stop,c.start,c.words,c.lead,c.tag⟩,
    fun _ l=>set_ne _ _ l,rfl,rfl,rfl⟩

def coat := paintOne ;;ₚ many 10 7

theorem coatRun (sc : Scalars P) (c : Control u R B E x)
    (a : Face u.n R x B w routes k) (h : Fits u R w) (mk : k∈w.cs) :
    ∃y,Runs sc u coat x y (31*physical u.n+26) ∧
      Control u R (B+7) E y ∧ Screen u R x y w routes k := by
  obtain ⟨v,e,b,j⟩:=paintOneRun sc c a h mk
  obtain ⟨y,n,h₁,keep,f,v₁,res⟩:=b.advance sc
  have low:=h.room
  exact ⟨y,(e.seq n).mono (by omega),h₁,
    fun i l m h=>(keep _ (by omega)).trans (j.keep i l m h),
    f.trans j.field,v₁.trans j.val,res.trans j.res,
    fun i l=>(keep _ (by unfold slot mark;omega)).trans (j.addr _ l),
    fun i l=>(keep _ (by unfold bank;omega)).trans (j.role _ l)⟩

def walk := loop (.le 12 10) coat

theorem walkRun (sc : Scalars P) (c : Control u R B (B+7*xs.length) x)
    (a : Faces u.n R x w routes B xs) (h : Fits u R w) (sub : xs⊆w.cs)
    (q : Snapshot u R x g w routes ks) :
    ∃y,Runs sc u walk x y (xs.length*(31*physical u.n+28)+1) ∧
      Alter u.n R x y ∧ Snapshot u R y g w routes (xs.reverse++ks) := by
  induction xs generalizing x B ks with
  | nil =>
    have eq : test x (.le 12 10) := by rw [test,c.stop,c.here,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u eq coat).mono (by omega),Alter.refl _ _ _,q⟩
  | cons k xs ih =>
    have go : ¬test x (.le 12 10) := by rw [test,c.stop,c.here,List.length_cons];omega
    obtain ⟨v,e,b,j⟩:=coatRun sc c a.1 h (sub List.mem_cons_self)
    rw [List.length_cons,show B+7*(xs.length+1)=B+7+7*xs.length by omega] at b
    obtain ⟨y,q₁,g,d⟩:=ih b (a.2.move (h.high j.alter)) (fun _ l=>sub (List.mem_cons_of_mem _ l))
      (j.next h.room q)
    refine ⟨y,(Runs.again go e q₁).mono ?_,j.alter.trans g,?_⟩
    · rw [List.length_cons,Nat.succ_mul xs.length];omega
    rw [List.reverse_cons,List.append_assoc]
    exact d

#print axioms Screen.alter
#print axioms Screen.next
#print axioms Control.advance
#print axioms coatRun
#print axioms walkRun

end PortSeat
