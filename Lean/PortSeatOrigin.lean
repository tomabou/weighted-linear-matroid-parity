import PortSeatTags
/-! Materialize mark, role, compact owner, and donor bases. All pointer advances are expanded into machine instructions. -/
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
open ParityPriceDigits (count)

structure Ruler (u : Input F P) (R : Nat) (x : Ctrl F P) (b o d : Nat) : Prop where
  dim : x.index 1=physical u.n
  start : x.index 13=mark u.n R
  words : x.index 14=b
  lead : x.index 15=o
  tag : x.index 16=d
  pairs : x.index 17=count u
  rank : x.index 18=u.m

def startOps (t : Table) : List Atom :=
  [.mov 13 12,.mov 14 12,.mov 15 12,.mov 16 12,.lit 35 (header t+10)]

def ruler (t : Table) :=
  (((PortArm.address t ;;ₚ block (startOps t)) ;;ₚ hop 35 1 12) ;;ₚ takeWord 1 17) ;;ₚ takeWord 4 18

theorem rulerRun (sc : Scalars P) (h : Space t u x) (ar : Arena t u R x) (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (ruler t) x y (439*physical u.n+80) ∧ Untouched x y 10 35 ∧
      Ruler u R y (mark u.n R) (mark u.n R) (mark u.n R) := by
  obtain ⟨v,e,z,a⟩:=PortArm.addressRun sc h ar dim
  let b:=after sc v (startOps t)
  have p : Runs sc u (block (startOps t)) v b 5:=straight sc u _ _
  have q:=hopRun sc u b 35 1 12 (by decide) (by decide) (by decide)
  rw [show b.index 1=physical u.n from a.dim] at q
  let m:=jumped b 35 12 (physical u.n)
  have whereAt : m.index 35=archive t u.n := by
    change header t+10+physical u.n*12=_
    unfold archive physical;omega
  have keep (i : Nat) (l : i<10 ∨ 35<i) : m.index i=x.index i := by
    simp only [m,b,jumped,startOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact z.keep _ (by omega)
  have low : 49≤archive t u.n := by
    have := StencilPivotWindow.ceiling t;unfold archive;omega
  obtain ⟨y₁,g,f,c₁,word,f₁⟩:=takeWordRun sc u 17 1 (by decide) whereAt low
  obtain ⟨y₂,k,j,_,value,j₁⟩:=takeWordRun sc u 18 4 (by decide) c₁ (by omega)
  have all:=f.link j
  have untouched (i : Nat) (l : i<17) : y₂.index i=m.index i :=
    (j₁ _ (by omega) (by omega)).trans (f₁ _ (by omega) (by omega))
  refine ⟨y₂,((((e.seq p).seq q).seq g).seq k).mono (by omega),
    ⟨fun i l=>(all.same i (by omega)).trans (keep i l),
      all.field.trans z.field,all.val.trans z.val,all.res.trans z.res⟩,
    (untouched _ (by decide)).trans a.dim,(untouched _ (by decide)).trans a.ptr,
    (untouched _ (by decide)).trans a.ptr,(untouched _ (by decide)).trans a.ptr,
    (untouched _ (by decide)).trans a.ptr,?_,?_⟩
  · rw [j₁ _ (by decide) (by decide),word,keep _ (by omega),h.pairs]
  rw [value,f.same _ (by omega),keep _ (by omega)]
  exact h.rank

def setBases := (hop 14 1 24 ;;ₚ hop 15 1 2) ;;ₚ hop 16 1 8

theorem basesRun (sc : Scalars P) (b : Ruler u R x (mark u.n R) (mark u.n R) (mark u.n R)) :
    ∃y,Runs sc u setBases x y (43*physical u.n+6) ∧ Untouched x y 11 16 ∧
      Ruler u R y (bank u.n R) (owner (mark u.n R) (physical u.n) 0) (tagsAt u.n R) := by
  let v:=jumped x 14 24 (physical u.n)
  let z:=jumped v 15 2 (physical u.n)
  let y:=jumped z 16 8 (physical u.n)
  have p:=hopRun sc u x 14 1 24 (by decide) (by decide) (by decide)
  have q:=hopRun sc u v 15 1 2 (by decide) (by decide) (by decide)
  have k:=hopRun sc u z 16 1 8 (by decide) (by decide) (by decide)
  rw [b.dim] at p
  rw [show v.index 1=physical u.n from b.dim] at q
  rw [show z.index 1=physical u.n from b.dim] at k
  refine ⟨y,((p.seq q).seq k).mono (by omega),⟨?_,rfl,rfl,rfl⟩,b.dim,b.start,?_,?_,?_,b.pairs,b.rank⟩
  · intro i l;unfold y z v jumped;repeat rw [set_ne _ _ (by omega)]
  · change x.index 14+physical u.n*24=_
    rw [b.words];unfold bank mark;omega
  · change x.index 15+physical u.n*2=_
    rw [b.lead];unfold owner;omega
  change x.index 16+physical u.n*8=_
  rw [b.tag];unfold tagsAt tagBank;omega

#print axioms rulerRun
#print axioms basesRun

end PortSeat
