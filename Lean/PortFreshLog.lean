import PortFreshPairs
import BoardSwing
import RebuildLive
import RebuildBorder
import RebuildRetire
import RebuildRep
import BoardDelete

/-!
Free slots are checked against the *entire* current phase, including
previously retired endpoints. Rotating a reversed child, exposing a
zero-price block and changing storage order consume no name. Only a
new fold or a pending copy can consume a fresh pair. Each charged fold
uses the next two explicit labels and derives the Calendar's fresh bits;
the tags themselves are not inspected by the machine.
-/
namespace PortFreshLog
open Lean.Grind ParityCode ParityPrice ForestLine.Executable BoardCalendar
open PortFreshPairs
open PortLedger (Record Valid)
open PortBill (physical lines dimensions)

variable {F P : Type} {s z : Log F P} {a : Desk F P} {xs : List Nat}
    {W i j k g m n : Nat} {d d' : Record} {c : Cutout}

def Free (s : Log F P) (i : Nat) :=
  2*i∉s.desk.shelf.axes ∧ 2*i+1∉s.desk.shelf.axes ∧
    s.used (2*i)=false ∧ s.used (2*i+1)=false

structure Ready (W : Nat) (s : Log F P) (xs : List Nat) : Prop where
  once : xs.Nodup
  unused : ∀ i∈xs,Free s i
  room : ∀ i∈xs,2*i+1<W
  high : ∀ i∈s.desk.shelf.axes,i<W

structure Stock (W g : Nat) (d : Record) (s : Log F P) (xs : List Nat) : Prop
    extends Ready W s xs where
  account : demand d+xs.length=quota g

theorem begin (a : Desk F P) (room : 32*g≤W)
    (size : a.shelf.axes.length≤6*g) (axis : ∀ i∈a.shelf.axes,i<W)
    (start : demand d=0) : Stock W g d (init a) (queue W g a.shelf.axes) := by
  refine ⟨⟨once _ _ _,?_,fun _ h => (availability h).1,axis⟩,by rw [start,Nat.zero_add,enough room size]⟩
  intro i hi
  have q := (availability hi).2
  exact ⟨q.1,q.2,rfl,rfl⟩

theorem launch (a : Desk F P) (hm : 0<m) (le : m≤n) (v : Valid (lines m n) d)
    (size : a.shelf.axes.length≤2*lines m n+2*(PortLedger.cuts d.start).length)
    (axis : ∀ i∈a.shelf.axes,i<physical n) (start : demand d=0) :
    Stock (physical n) (lines m n) d (init a)
      (queue (physical n) (lines m n) a.shelf.axes) := by
  have lim := PortLedger.forest_bound v.initial
  exact begin a (dimensions hm le).2 (by omega) axis start

theorem Stock.pop (h : Stock W g d s xs) (pos : 0<g) (v : Valid g d')
    (actual : demand d'=demand d+1) :
    ∃ i ys, xs=i::ys ∧ Ready W s (i::ys) ∧ demand d'+ys.length=quota g := by
  have lim := cost pos v
  have eq := h.account
  cases xs with
  | nil => rw [List.length_nil] at eq;omega
  | cons i ys =>
    rw [List.length_cons] at eq
    exact ⟨i,ys,rfl,h.toReady,by omega⟩

theorem Ready.fresh (h : Ready W s (i::xs)) (c : Cutout) :
    s.desk.shelf.Fresh (s.desk.tag c (2*i) (2*i+1)) ∧
    s.used (2*i)=false ∧ s.used (2*i+1)=false ∧ 2*i+1<W := by
  obtain ⟨l,r,tl,tr⟩ := h.unused _ List.mem_cons_self
  exact ⟨⟨l,r,Nat.ne_of_lt (Nat.lt_succ_self _)⟩,tl,tr,h.room _ List.mem_cons_self⟩

theorem Ready.layout (h : Ready W s xs)
    (eq : a.shelf.axes.Perm s.desk.shelf.axes) : Ready W (s.rebind a) xs := by
  refine ⟨h.once,?_,h.room,fun _ p=>h.high _ (eq.mem_iff.mp p)⟩
  intro i hi
  obtain ⟨l,r,t,d⟩ := h.unused i hi
  exact ⟨fun p=>l (eq.mem_iff.mp p),fun p=>r (eq.mem_iff.mp p),t,d⟩

theorem Ready.enter (h : Ready W s xs) (p : Nat→Bool) (u : a.shelf.axes⊆s.desk.shelf.axes) :
    Ready W (s.enter a p) xs := by
  refine ⟨h.once,?_,h.room,fun _ z=>h.high _ (u z)⟩
  intro i hi
  obtain ⟨l,r,t,d⟩ := h.unused i hi
  exact ⟨fun z=>l (u z),fun z=>r (u z),by simp [Log.enter,t,l],by simp [Log.enter,d,r]⟩

theorem Ready.wake (h : Ready W s xs) (p : Roster) (a b : Nat) :
    Ready W (s.wake p a b) xs := h.enter _ (List.Subset.refl _)

theorem Ready.turn (h : Ready W s xs) (p : Roster) (a : Nat) :
    Ready W (s.turn p a) xs := h.wake p a p.stem

theorem Ready.paste (h : Ready W s xs) (M K : Nat→Nat→F) :
    Ready W (s.paste M K) xs := h.enter _ (List.Subset.refl _)

variable [Field F]

theorem Ready.scrub (h : Ready W s xs) (d r : Nat) :
    Ready W (s.scrub d r) xs := h.layout (List.Perm.refl _)

theorem Ready.swing (h : Ready W s xs) (d r : Nat) :
    Ready W (s.swing d r) xs := h.enter _ (List.Subset.refl _)

variable [IntModule P]

omit [Field F] in
theorem Ready.tick (h : Ready W s xs) (δ : Lex P) : Ready W (s.tick δ) xs :=
  ⟨h.once,h.unused,h.room,h.high⟩

theorem Ready.expand {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
    {key owner : Nat→Nat} (h : Ready W s xs) (ds : Charted s b)
    (zero : RebuildBorder.Border (RebuildRetire.retired b k m) b k)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)) :
    Ready W (s.expand b k m key owner) xs := by
  have eq : (s.expand b k m key owner).desk.shelf.axes.Perm (RebuildRetire.retired b k m).w.panel :=
    RebuildRep.concat (s:=RebuildRetire.retired b k m) part
  apply h.enter
  intro i hi
  exact ds.axes.mem_iff.mpr (RebuildBorderShape.insidePanel zero.toExt (eq.mem_iff.mp hi))

variable [LE P] {sc : Scalars P}

theorem Ready.plan (h : Ready W s (i::xs)) (v : s.desk.LiveState sc) :
    s.desk.s.fresh (2*i) (2*i+1) := by
  obtain ⟨l,r,_,_⟩ := h.unused i List.mem_cons_self
  exact ⟨Bool.eq_false_iff.mpr (fun p=>l (v.bound _ p)),
    Bool.eq_false_iff.mpr (fun p=>r (v.bound _ p)),Nat.ne_of_lt (Nat.lt_succ_self _)⟩

theorem Ready.fold (h : Ready W s (i::xs)) (c : Cutout) :
    Ready W (s.fold c (2*i) (2*i+1)) xs := by
  obtain ⟨nd,tail⟩ := List.nodup_cons.mp h.once
  have live (k : Nat) (q : k∈(s.fold c (2*i) (2*i+1)).desk.shelf.axes) :
      k∈s.desk.shelf.axes ∨ k=2*i ∨ k=2*i+1 := by
    rcases (Shelf.axisRead (s:=s.desk.shelf) (d:=s.desk.tag c (2*i) (2*i+1))).mp q with p|p
    · exact .inl p
    exact .inr p.2
  refine ⟨tail,?_,fun _ hi=>h.room _ (List.mem_cons_of_mem _ hi),?_⟩
  · intro j hj
    have ne : i≠j := fun e=>nd (e.symm ▸ hj)
    obtain ⟨l,r,tl,tr⟩ := h.unused j (List.mem_cons_of_mem _ hj)
    exact ⟨fun z=>by have := (live _ z).resolve_left l;omega,
      fun z=>by have := (live _ z).resolve_left r;omega,
      by simp [Log.fold,Log.enter,l,tl],by simp [Log.fold,Log.enter,r,tr]⟩
  intro j hj
  have top := h.room i List.mem_cons_self
  rcases live j hj with p|p|p
  · exact h.high j p
  · omega
  omega

theorem Stock.fold (h : Stock W g d s xs) (pos : 0<g) (v : Valid g d')
    (actual : demand d'=demand d+1) (live : s.desk.LiveState sc) (c : Cutout)
    (plan : ∀ t b, s.desk.s.fresh t b → s.desk.s.Plan c t b) :
    ∃ i tail, xs=i::tail ∧ 2*i+1<W ∧
      s.desk.shelf.Fresh (s.desk.tag c (2*i) (2*i+1)) ∧
      History sc s (s.fold c (2*i) (2*i+1)) ∧
      Stock W g d' (s.fold c (2*i) (2*i+1)) tail := by
  obtain ⟨i,ys,rfl,ready,eq⟩ := h.pop pos v actual
  obtain ⟨fresh,nt,nd,room⟩ := ready.fresh c
  exact ⟨i,ys,rfl,room,fresh,.fold live (plan _ _ (ready.plan live)) fresh nt nd,ready.fold c,eq⟩

#print axioms launch
#print axioms Ready.expand
#print axioms Stock.fold
end PortFreshLog
