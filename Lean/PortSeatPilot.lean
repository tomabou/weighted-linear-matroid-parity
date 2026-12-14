import PortSeatLoad
/-! Compute the owner address from the compact key by unary address arithmetic. -/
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

abbrev operator (u : Input F P) (R k : Nat) :=
  owner (mark u.n R) (physical u.n) (grand u+k)

abbrev tag (u : Input F P) (R k : Nat) :=
  tagBank (mark u.n R) (physical u.n)+(grand u+k)

def mountList : List Atom := [.lit 20 0,.mov 21 13,.mov 22 14,.mov 25 15,.lit 27 0]
def pilot := (mount ;;ₚ block mountList) ;;ₚ hop 25 28 4

theorem pilotRun (sc : Scalars P)
    (c : Control u R B E x) (l : 128≤R) (a : Face u.n R x B w routes k) :
    ∃y,Runs sc u pilot x y (18+7*k) ∧ Untouched x y 11 35 ∧
      Control u R B E y ∧ y.index 28=k ∧
      Brush y (mark u.n R) (bank u.n R) (x.index (B+3)) (x.index (B+1))
        (operator u R k) (bud w k) 0 := by
  obtain ⟨v,p,h⟩:=mountRun sc c l a
  let b:=after sc v mountList
  have m : Runs sc u (block mountList) v b 5:=straight sc u _ _
  have n := hopRun sc u b 25 28 4 (by decide) (by decide) (by decide)
  rw [show b.index 28=k from h.name] at n
  let y:=jumped b 25 4 k
  have keep (i : Nat) (r : i≠11) (lo : i<20 ∨ 22<i) (n : i≠25) (o : i≠27) :
      y.index i=v.index i := by
    simp only [y,b,mountList,jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have c₁:=c.move h.keep
  refine ⟨y,((p.seq m).seq n).mono (by omega),
    ⟨fun i r=>(keep _ (by omega) (by omega) (by omega) (by omega)).trans (h.quiet.same _ r),
      h.quiet.field,h.quiet.val,h.quiet.res⟩,
    c₁.move (fun i t g=>keep _ g (by omega) (by omega) (by omega)),h.name,?_⟩
  refine ⟨rfl,c₁.start,c₁.words,h.mask,h.route,?_,h.bud,rfl⟩
  change v.index 15+k*4=_
  rw [c₁.lead];unfold operator owner;omega

structure Screen (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (w : Books P) (routes : Nat→List Nat) (k : Nat) : Prop where
  keep : ∀j,j<10 ∨ 48<j → (∀r<physical u.n,j≠slot (mark u.n R) r) →
    j<bank u.n R ∨ bank u.n R+physical u.n≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  addr : ∀i<physical u.n,y.index (slot (mark u.n R) i)=
    if cabin w k i then operator u R k else x.index (slot (mark u.n R) i)
  role : ∀i<physical u.n,y.index (bank u.n R+i)=
    if cabin w k i then localCode w routes k i else x.index (bank u.n R+i)

def paintOne := pilot ;;ₚ rain

theorem paintOneRun (sc : Scalars P) (c : Control u R B E x)
    (a : Face u.n R x B w routes k) (h : Fits u R w) (mk : k∈w.cs) :
    ∃y,Runs sc u paintOne x y (31*physical u.n+19) ∧
      Control u R B E y ∧ Screen u R x y w routes k := by
  obtain ⟨v,p,f,ctl,_,b⟩:=pilotRun sc c h.room a
  have lo:=h.room
  have high:=h.bound _ mk
  have m:=a.bitBase
  have l:=a.gateBase
  obtain ⟨y,q,g⟩:=rainRun sc u (routes:=routes) b ctl.dim
    (by unfold mark;omega) (by unfold mark bank;omega)
    (by unfold bank;omega) (by unfold bank;omega)
    (fun i e=>(f.same _ (by omega)).trans (a.bit _ e))
    (fun i e on=>(f.same _ (by omega)).trans (a.gate _ e on))
  refine ⟨y,(p.seq q).mono (by omega),
    ctl.move (fun i e _=>g.small (by unfold mark;omega)
      (by unfold mark bank;omega) (by unfold safe;omega) (by omega)),⟨fun _ s a b=>
      (g.keep _ (by unfold safe;omega) a b).trans (f.same _ (by omega)),g.field.trans f.field,
      g.val.trans f.val,g.res.trans f.res,?_,?_⟩⟩
  · intro i e
    rw [g.owner _ e,f.same _ (by unfold slot mark;omega)]
  intro i e
  rw [g.seat _ e,f.same _ (by unfold bank;omega)]
#print axioms pilotRun
#print axioms paintOneRun

end PortSeat
