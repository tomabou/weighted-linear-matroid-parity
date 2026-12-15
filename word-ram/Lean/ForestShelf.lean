import ForestNeck
import ForestFuse
import ForestBorder

/-!
A reusable, proof-free board operation for the next contraction.
A source contraction uses no dummy. Every normal contraction consumes
one row name and one column name, irrespective of orientation; the
inverse-action table is extended explicitly.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPad ParityBridge ParityExplore ParityInsert
  ParityProjection ForestErasure
variable {F P Q : Type} [Field F]

structure Shelf (F : Type) where
  B : List Nat
  N : List Nat
  D : List Nat
  E : List Nat
  M : Nat → Nat → F
  K : Nat → Nat → F

structure Clip where
  stem : Option Nat
  gate : Nat
  tip : Nat
  bud : Nat
  inside : Nat → Bool

def Cutout.clip (c : Cutout) (block : Nat → Nat) (prev : Nat → Option Nat)
    (gate : Nat → Nat) (tip bud : Nat) : Clip :=
  ⟨c.parent block prev,gate c.neck,tip,bud,fun i =>
    decide (i ≠ tip ∧ i ≠ bud ∧ block i ∈ c.keys block)⟩

namespace Shelf
variable (s : Shelf F) (d : Clip)

def rows := s.B ++ s.D
def cols := s.N ++ s.E
def axes := s.rows ++ s.cols

def Fresh := d.tip ∉ s.axes ∧ d.bud ∉ s.axes ∧ d.tip ≠ d.bud

def Represents (u : Input F P) :=
  ParityBridge.Represents (matrix u) u.rows s.B s.N s.D s.E s.M s.K

def Box := ∀ i j, s.M i j ≠ 0 → i ∈ s.rows ∧ j ∈ s.cols
def Sparse := s.axes.Nodup ∧ s.Box

def prepare (r : Nat) (row : Bool) (t b : Nat) : Shelf F :=
  let C := create row d.inside d.inside s.M r d.gate t b
  ⟨s.B,s.N,t::s.D,b::s.E,C,extendK C s.K t b s.E⟩

def applyClip : Shelf F :=
  match d.stem with
  | none => s
  | some r =>
    if r ∈ s.rows then s.prepare d r false d.tip d.bud
    else s.prepare d r true d.bud d.tip

theorem basis : (s.applyClip d).B = s.B ∧ (s.applyClip d).N = s.N := by
  unfold applyClip
  cases d.stem with
  | none => exact ⟨rfl,rfl⟩
  | some => dsimp only; split <;> exact ⟨rfl,rfl⟩

theorem sizes :
    (s.applyClip d).D.length = s.D.length + d.stem.toList.length ∧
    (s.applyClip d).E.length = s.E.length + d.stem.toList.length := by
  unfold applyClip
  cases d.stem with
  | none => exact ⟨rfl,rfl⟩
  | some => dsimp only; split <;> exact ⟨rfl,rfl⟩

variable {s d} {u : Input F P} {r t b i j : Nat}

theorem represent (v : s.Represents u) (fresh : s.Fresh d) :
    (s.applyClip d).Represents u := by
  obtain ⟨ht,hb,_⟩ := fresh
  rw [axes,List.mem_append,_root_.not_or] at ht hb
  unfold applyClip
  cases d.stem with
  | none => exact v
  | some =>
    dsimp only
    split
    · exact create_ok v ht.1 hb.2 false _ _ _ _
    exact create_ok v hb.1 ht.2 true _ _ _ _

omit [Field F] in
theorem inside {c : Cutout} {f : Nat → Nat} {prev : Nat → Option Nat} {g : Nat → Nat}
    (fresh : s.Fresh (c.clip f prev g t b)) (hi : i ∈ s.axes) :
    (c.clip f prev g t b).inside i = true ↔ f i ∈ c.keys f := by
  have ht : i ≠ t := fun e => fresh.1 (e ▸ hi)
  have hb : i ≠ b := fun e => fresh.2.1 (e ▸ hi)
  simp [Cutout.clip,ht,hb]

theorem atBud (c : Cutout) (f : Nat → Nat) (prev : Nat → Option Nat)
    (g : Nat → Nat) (t b : Nat) : (c.clip f prev g t b).inside b = false := by
  simp [Cutout.clip]

theorem noCross (v : s.Sparse) (hr : r ∈ s.rows) : r ∉ s.cols :=
  fun m => (List.nodup_append.mp v.1).2.2 _ hr _ m rfl

theorem vanish (v : s.Sparse) (fresh : s.Fresh d) (pr : d.stem = some r)
    (e : ParityNonzero.edge s.M s.rows s.cols r d.gate) (ho : d.inside r = false)
    (hb : d.inside d.bud = false) (hi : d.inside i = true) :
    ¬Touch (s.applyClip d).M r i := by
  have hr : r ∈ s.axes := e.elim (fun a => List.mem_append_left _ a.1)
    (fun a => List.mem_append_right _ a.2.1)
  have rt : r ≠ d.tip := fun eq => fresh.1 (eq ▸ hr)
  have rb : r ≠ d.bud := fun eq => fresh.2.1 (eq ▸ hr)
  simp only [applyClip,pr]
  rcases e with ⟨row,_,nz⟩|⟨_,col,nz⟩
  · rw [ite_eq_left row]
    have z : s.M i r = 0 := Classical.byContradiction fun ne => noCross v row (v.2 _ _ ne).2
    have c := clear nz ho hb rt hi
    have d' : (s.prepare d r false d.tip d.bud).M i r = 0 := by
      simp only [prepare,create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right rb,
        alpha,external,ho,hi,z]
      split <;> grind
    exact fun a => a.elim (fun n => n c) (fun n => n d')
  rw [ite_eq_right (show r ∉ s.rows from fun a => noCross v a col)]
  have z : s.M r i = 0 := Classical.byContradiction fun ne => noCross v (v.2 _ _ ne).1 col
  have c := reversed nz ho hb rt hi
  have d' : (s.prepare d r true d.bud d.tip).M r i = 0 := by
    simp only [prepare,create,↓reduceIte,border,ite_eq_right rb,
      alpha,external,turn,ho,hi,z]
    split <;> grind
  exact fun a => a.elim (fun n => n d') (fun n => n c)

variable [IntModule Q] [LE Q] [LT Q]

def fromPanel (p : Panel F Q) : Shelf F :=
  ⟨p.B,p.N,p.D++p.U,p.E++p.W,p.M,p.K⟩

theorem valid {p : Panel F Q} (v : Valid u p) :
    (fromPanel p).Represents u ∧ (fromPanel p).Sparse := ⟨v.rep,v.nd,v.support⟩

#print axioms basis
#print axioms sizes
#print axioms represent
#print axioms inside
#print axioms atBud
#print axioms noCross
#print axioms vanish
#print axioms valid

end Shelf
end ForestLine.Executable
