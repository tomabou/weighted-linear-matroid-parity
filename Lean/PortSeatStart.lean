import PortSeatBand
/-! Physical restart: seat the axes, evaluate the row parity of each pair, and seed every owner and predecessor location. -/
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

def bare (P : Type) [IntModule P] : Book P :=
  ⟨⟨fun i=>i/2,fun _=>false,fun _=>.idle,fun _=>0⟩,[],fun _=>0,fun _=>0,
    fun _=>none,fun _=>0,fun _=>0,fun _=>false,0⟩

structure Snapshot (u : Input F P) (R : Nat) (x : Ctrl F P) (g : Shelf F)
    (w : Books P) (routes : Nat→List Nat) (ks : List Nat) : Prop where
  addr : ∀i<physical u.n,
    x.index (slot (mark u.n R) i)=owner (mark u.n R) (physical u.n) (label u w ks i)
  name : ∀i<physical u.n,x.index (slot (mark u.n R) i+1)=i+1
  links : PortArm.Links (mark u.n R) (physical u.n) x (bare P)
  data : ∀i<physical u.n,x.index (bank u.n R+i)=color g w routes ks i
  empty : Tagged (mark u.n R) (physical u.n) x (fun _=>none)

def boot (t : Table) :=
  (roster t ;;ₚ PortRole.seed t) ;;ₚ PortArm.Seed.program t

theorem startRun (sc : Scalars P) (h : Rank t u p₀ x g)
    (sp : Space t u x) (ar : Arena t u R x) (wide : 128≤header t) :
    ∃y,Runs sc u (boot t) x y (cost (physical u.n)+924*physical u.n+153) ∧
      Pass t u R x y ∧ Encoded t u (PortRoster.initial g.rows g.cols) y ∧
      ∀ (w : Books P) routes, Snapshot u R y g w routes [] := by
  obtain ⟨v,a,c,e,_⟩:=rosterRun sc h
  have p : Pass t u R x v := ⟨fun i l _ m=>c.same i (by omega) m,c.field,c.val,c.res⟩
  obtain ⟨sp₁,ar₁,dim₁⟩:=p.space ar sp
  obtain ⟨z,b,s,r⟩ := PortRole.seedRun sc wide sp₁ ar₁ (dim₁.trans h.size) e
  have g₁ : Alter u.n R v z := ⟨fun i l o=>s.keep i (by omega) o.2,s.field,s.val,s.res⟩
  obtain ⟨sp₂,ar₂,dim₂⟩:=(p.alter g₁).space ar sp
  have raw : PortArm.Seed.Blank (bare P) (fun _=>none) :=
    ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
  obtain ⟨y,m,l,dir,tags⟩:=PortArm.Seed.programRun sc sp₂ ar₂ (dim₂.trans h.size) raw
  have g₂ : Alter u.n R z y := ⟨fun i j o=>l.same i (by omega) o.1,l.field,l.val,l.res⟩
  refine ⟨y,((a.seq b).seq m).mono (by omega),p.alter (g₁.trans g₂),(g₁.trans g₂).encoded ar₁ e,?_⟩
  intro w routes
  refine ⟨dir.slots.addr,dir.slots.name,dir.links,?_,tags⟩
  intro i k
  have room := PortRole.space ar wide
  exact (l.same _ (by unfold bank;omega) (by unfold mark bank;omega)).trans (r i k)

theorem Snapshot.directory (d : Snapshot u R x g w routes w.cs)
    (rank : ∀k∈w.cs,grand u+k<physical u.n) (origin : Lex P) :
    Directory (mark u.n R) (physical u.n) x (desk u g w origin routes).s := by
  refine ⟨⟨?_,d.addr,d.name⟩,d.links.prev,d.links.gate,d.links.name⟩
  intro i lt
  change label u w w.cs i<physical u.n
  unfold label
  split
  next k y => exact rank _ (List.mem_of_find?_eq_some y)
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt

theorem Snapshot.words (d : Snapshot u R x g w routes w.cs)
    (a : Vault sc u g w) (even : u.m%2=0) (bounds : ∀i∈g.axes,i<physical u.n)
    (origin : Lex P) : Words u.n R x (desk u g w origin routes) := by
  intro i m
  exact (d.data i (bounds _ m)).trans (colorRead a even m routes)
#print axioms startRun
#print axioms Snapshot.directory
#print axioms Snapshot.words

end PortSeat
