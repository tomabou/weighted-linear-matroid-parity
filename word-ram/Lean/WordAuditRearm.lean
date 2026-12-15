import WordAuditShape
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

variable {F:Type} [Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

open Merge (inside)

def restore : List Code :=
  [.ordinary (.mov (.reg 11) (.reg 23)),
   .ordinary (.mov (.reg 8) (.reg 21))]

theorem Template.adjust (h:Template σ a T P Q D N)
    (head:index τ 11=a) (dest:index τ 8=index σ 8)
    (keep:∀i,Small b i→(i=2 ∨ i=12 ∨ i=13 ∨ 21≤i)→i<P→i<Q→index τ i=index σ i) :
    Template τ a T P Q D N := by
  have lo:=h.left
  have hi:=h.right
  have hold (i:Nat) (lt:i≤26) (ok:i=2 ∨ i=12 ∨ i=13 ∨ 21≤i) : index τ i=index σ i :=
    keep i (h.shape.directory.hi.down (by have:=h.root;omega)) ok (by omega) (by omega)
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

theorem Template.rearm (h:Template σ a T P Q D N) (frame:Agenda.Frame σ τ P Q N)
    (L:Lines b pc restore prog) (start:τ.pc.val=pc) :
    ∃υ,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) 2 ∧
      υ.pc.val=pc+2 ∧ Template υ a T P Q D N ∧
      (∀i,Small b i→i≠11→i≠8→index υ i=index τ i) ∧
      Agenda.Frame σ υ P Q N ∧ υ.data=τ.data ∧ υ.out=τ.out := by
  have room:Small b (pc+2):=L.cap
  let u:=set τ 11 (index τ 23)
  let v:=set u 8 (index u 21)
  have p1:u.pc.val=pc+1:=setpc start (room.down (by omega))
  have p2:v.pc.val=pc+2:=setpc p1 room
  have e0:WordRAM.Native.Tick C I prog ⟨τ,H⟩ (.step ⟨u,H⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 11) (.reg 23)) (show 0<2 by decide) start rfl rfl
  have e1:WordRAM.Native.Tick C I prog ⟨u,H⟩ (.step ⟨v,H⟩) 1:=
    L.issue (i:=1) (op:=.mov (.reg 8) (.reg 21)) (show 1<2 by decide) p1 rfl rfl
  have sm (i:Nat) (le:i≤26):Small b i:=h.shape.directory.hi.down (by have:=h.root;omega)
  have keep (i:Nat) (si:Small b i) (ne:i≠11) (ne':i≠8):index v i=index τ i:=by
    unfold v u
    rw [set_index si (sm 8 (by decide)) ne',set_index si (sm 11 (by decide)) ne]
  have lo:=h.left
  have hi:=h.right
  have src (i:Nat) (h21:21≤i) (h26:i≤26):index τ i=index σ i:=
    frame.keep _ (sm i h26) (by omega) (.inl (by omega)) (.inl (by omega))
  have head:index v 11=a:=by
    unfold v u
    rw [set_index (sm 11 (by decide)) (sm 8 (by decide)) (by decide),set_ok (inside τ 23),
      src 23 (by decide) (by decide),h.original]
  have seedAt:index v 8=index σ 8:=by
    unfold v
    rw [set_ok (inside u 21)]
    unfold u
    rw [set_index (sm 21 (by decide)) (sm 11 (by decide)) (by decide),
      src 21 (by decide) (by decide),h.stay]
  have final:Agenda.Frame σ v P Q N:=by
    refine ⟨?_,frame.data,frame.out⟩
    intro i si ok left right
    exact (keep i si (by omega) (by omega)).trans (frame.keep i si ok left right)
  refine ⟨v,.more e0 (.one e1),p2,h.adjust head seedAt ?_,keep,final,rfl,rfl⟩
  intro i si ok left right
  exact final.keep i si (by omega) (.inl left) (.inl right)

#print axioms Template.rearm
end WordAudit.Foreign.Weave
