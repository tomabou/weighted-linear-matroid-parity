import WordAuditChamber
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

variable {σ τ υ:State b w}

open Merge (inside)

theorem Template.renew (h:Template σ a T P Q D N)
    (head:index τ 11=a) (dest:index τ 8=index σ 8)
    (keep:∀i,Small b i→(i=2 ∨ i=12 ∨ i=13 ∨ (21≤i ∧ i<24) ∨ a≤i ∨ T≤i)→i<P→i<Q→index τ i=index σ i) :
    Template τ a T P Q D N := by
  have lo:=h.left
  have hi:=h.right
  have hold (i:Nat) (lt:i≤26) (ok:i=2 ∨ i=12 ∨ i=13 ∨ (21≤i ∧ i<24)) : index τ i=index σ i :=
    keep i (h.shape.directory.hi.down (by have:=h.root;omega)) (by omega) (by omega) (by omega)
  have sh:=h.shape
  refine ⟨⟨⟨sh.prepare.lo,sh.prepare.hi,head,?_⟩,
    (hold 12 (by decide) (by decide)).trans sh.limit,sh.region,
    ⟨sh.directory.lo,sh.directory.hi,?_⟩,sh.root,sh.disjoint,
    (hold 2 (by decide) (by decide)).trans sh.empty,
    (hold 13 (by decide) (by decide)).trans sh.row,
    rfl,rfl,dest.trans sh.dest,sh.pStart,sh.qStart⟩,by rw [dest];exact h.openAt,
    (hold 21 (by decide) (by decide)).trans (h.stay.trans dest.symm),
    by rw [hold 22 (by decide) (by decide),dest,h.tail],
    (hold 23 (by decide) (by decide)).trans h.original,lo,hi,h.root,h.start⟩
  · intro i j hit
    have bound:i<(agenda D P Q N).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have top:=h.start
    have left:=sh.region.left
    have right:=sh.region.right
    exact (keep _ (sh.prepare.hi.down (by omega)) (by omega)
      (by omega) (by omega)).trans (sh.prepare.cells _ _ hit)
  intro i j hit
  have bound:i<(tree D Q N T).length:=(List.getElem?_eq_some_iff.mp hit).choose
  have top:=h.root
  obtain ⟨left,right⟩:=sh.disjoint
  exact (keep _ (sh.directory.hi.down (by omega)) (by omega)
    (by omega) (by omega)).trans (sh.directory.cells _ _ hit)


open WordRAM.FieldCPU.Portal.Loop (Armed)

/-- A parked template remains usable while the main field program owns register 2.
The event arguments, deck cursors and ordinary activation pointers are free. -/
def Stowed (σ:State b w) (a T P Q D N:Nat) :=
  ∃ρ:State b w, Template ρ a T P Q D N ∧
    ∀i,Small b i→(i=8 ∨ i=11 ∨ i=12 ∨ i=13 ∨ (21≤i ∧ i<24) ∨ a≤i ∨ T≤i)→
      i<P→i<Q→index σ i=index ρ i

theorem Template.stowed (h:Template σ a T P Q D N) : Stowed σ a T P Q D N :=
  ⟨σ,h,fun _ _ _ _ _=>rfl⟩

theorem Stowed.keep (h:Stowed σ a T P Q D N)
    (held:∀i,Small b i→(i=8 ∨ i=11 ∨ i=12 ∨ i=13 ∨ (21≤i ∧ i<24) ∨ a≤i ∨ T≤i)→
      i<P→i<Q→index τ i=index σ i) :
    Stowed τ a T P Q D N:=by
  obtain ⟨y,src,off⟩:=h
  exact ⟨y,src,fun i si lo lt rt=>(held i si lo lt rt).trans (off i si lo lt rt)⟩

theorem Stowed.wake (h:Stowed σ a T P Q D N) (save:Armed σ τ) :
    Template τ a T P Q D N:=by
  obtain ⟨y,src,off⟩:=h
  have lo:=src.left
  have hi:=src.right
  have lt:=src.start
  have ht:=src.root
  have sm (i:Nat) (bound:i≤26):Small b i:=src.shape.directory.hi.down (by omega)
  refine src.renew ?_ ?_ ?_
  · rw [save.keep 11 (sm 11 (by decide)) (by decide) (by decide) (by decide) (by decide),
      off _ (sm 11 (by decide)) (by omega) (by omega) (by omega),src.shape.prepare.head]
  · rw [save.keep 8 (sm 8 (by decide)) (by decide) (by decide) (by decide) (by decide)]
    exact off _ (sm 8 (by decide)) (by omega) (by omega) (by omega)
  intro i si ok l r
  by_cases e:i=2
  · subst i;exact save.empty.trans src.shape.empty.symm
  exact (save.keep i si (by omega) e (by omega) (by omega)).trans (off i si (by omega) l r)

structure Corridor (σ:State b w) (name:Nat→Nat) (xs:List Nat) : Prop where
  low:26<index σ 25
  stop:index σ 25+xs.length=index σ 24
  left:index σ 25+xs.length≤index σ 8 ∨ index σ 8+xs.length≤index σ 25
  data:Loaded σ (index σ 25) name xs

theorem Corridor.opened {name:Nat→Nat} (h:Corridor σ name xs) (save:Armed σ τ) :
    Merge.Deck τ 6 name xs xs.length:=by
  have lim:Small b 8:=(inside σ 25).down (by have:=h.low;omega)
  have dest:=save.keep 8 lim (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [save.start];have:=h.low;omega,by rw [save.start,save.stop,h.stop],
    by rw [save.start,dest];exact h.left,?_⟩
  intro j i hit
  have lt:j<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  have hi:Small b (index σ 25+j):=(inside σ 24).down (by have:=h.stop;omega)
  have lo:=h.low
  rw [save.start,save.keep _ hi (by omega) (by omega) (by omega) (by omega)]
  exact h.data j i hit

#print axioms Stowed.wake
#print axioms Corridor.opened
end WordAudit.Foreign.Weave
