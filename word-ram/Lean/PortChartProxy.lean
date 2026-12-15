import PortChartVisit

/-!
# Allocate fresh copies by pulling back the old two endpoint masks

Every used cut's prospective pair has the same membership pattern
in all old cuts as its old pair. Distinctness follows from the live
shelf maximum. No set of unlabelled reserved names is an input.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

def gateAt (S : Nat → Bool) (r c : Nat) : Gate Nat :=
  if h : S r ≠ S c then
    ⟨r,c,S r,fun x => decide (S x = S r),by simp,by simp [Ne.symm h]⟩
  else ParityBare.door 0 0

theorem gateRead {S : Nat → Bool} {r c : Nat} (h : S r ≠ S c) :
    (gateAt S r c).row = r ∧ (gateAt S r c).col = c ∧
    (gateAt S r c).tipRow = S r ∧
    (∀ x, (gateAt S r c).mark x = true ↔ S x = S r) ∧
    ∀ x, inside (gateAt S r c) x ↔ S x = true := by
  rw [gateAt,dite_eq_left h]
  refine ⟨rfl,rfl,rfl,fun _ => ⟨of_decide_eq_true,decide_eq_true⟩,?_⟩
  intro x
  change decide (S x = S r) = S r ↔ S x = true
  cases S r <;> cases S x <;> decide

#print axioms gateRead
namespace Books
variable (w : Books P) (n : Nat) (L : List Nat)

def copied (i : Nat) :=
  if i/2 < n then i
  else if i%2 = 0 then (w.link (i/2-n)).1 else (w.link (i/2-n)).2

def zones (k i : Nat) := w.sets k (w.copied n i)

def freshPair (n k : Nat) := (2*n+2*k,2*n+2*k+1)

def names (k : Nat) :=
  if (w.link k).1 ∈ L then freshPair n k else w.link k

def namesGate (k : Nat) :=
  gateAt (w.zones n k) (w.names n L k).1 (w.names n L k).2

def retained := w.cs.reverse.filter (fun k => decide ((w.link k).1 ∉ L))

def replacements [IntModule P] [LE P] [DecidableEq P] :=
  w.cs.reverse.filter (fun k => decide ((w.link k).1 ∈ L ∧ w.q k ≠ 0))

theorem clone (k : Nat) : w.copied n (freshPair n k).1 = (w.link k).1 ∧
    w.copied n (freshPair n k).2 = (w.link k).2 := by
  change w.copied n (2*n+2*k) = (w.link k).1 ∧ w.copied n (2*n+2*k+1) = (w.link k).2
  unfold copied
  rw [ite_eq_right (show ¬ (2*n+2*k)/2 < n by omega),ite_eq_left (show (2*n+2*k)%2=0 by omega),
    ite_eq_right (show ¬ (2*n+2*k+1)/2 < n by omega),ite_eq_right (show ¬(2*n+2*k+1)%2=0 by omega),
    show (2*n+2*k)/2-n=k by omega, show (2*n+2*k+1)/2-n=k by omega]
  exact ⟨rfl,rfl⟩

theorem here {i : Nat} (h : i/2 < n) : w.copied n i = i := ite_eq_left h

theorem present (w : Books P) {i : Nat} (h : i ∈ a.shelf.axes) :
    w.copied a.vacant i = i := by
  have lt : i < a.vacant := Desk.spareGt h
  exact w.here _ (by omega)

theorem oldZone (w : Books P) {i : Nat} (h : i ∈ a.shelf.axes) (k : Nat) :
    w.zones a.vacant k i = w.sets k i := congrArg _ (w.present (a:=a) h)

theorem retainedAt : k ∈ w.retained L ↔ k ∈ w.cs ∧ (w.link k).1 ∉ L := by
  simp only [retained,List.mem_filter,List.mem_reverse,decide_eq_true_eq]

theorem replaceAt [IntModule P] [LE P] [DecidableEq P] :
    k ∈ w.replacements L ↔ k ∈ w.cs ∧ (w.link k).1 ∈ L ∧ w.q k ≠ 0 := by
  simp only [replacements,List.mem_filter,List.mem_reverse,decide_eq_true_eq]

#print axioms clone
#print axioms here
#print axioms present
#print axioms oldZone
#print axioms retainedAt
#print axioms replaceAt
end Books

namespace Network
variable (h : Network u a mark w)
include h

theorem proxy (L : List Nat) (m : k ∈ w.cs) :
    w.copied a.vacant (w.names a.vacant L k).1 = (w.link k).1 ∧
    w.copied a.vacant (w.names a.vacant L k).2 = (w.link k).2 := by
  unfold Books.names
  split
  · exact w.clone _ _
  exact ⟨w.present (a:=a) (h.axes m).1,w.present (a:=a) (h.axes m).2⟩

theorem gateway (L : List Nat) (m : k ∈ w.cs) :
    let g := w.namesGate a.vacant L k
    g.row = (w.names a.vacant L k).1 ∧ g.col = (w.names a.vacant L k).2 ∧
    g.tipRow = w.sets k (w.link k).1 ∧
    (∀ x, g.mark x = true ↔ w.zones a.vacant k x = w.sets k (w.link k).1) ∧
    ∀ x, inside g x ↔ w.zones a.vacant k x = true := by
  have ⟨r,c⟩ := h.proxy L m
  have left := congrArg (w.sets k) r
  have right := congrArg (w.sets k) c
  change w.zones a.vacant k _ = _ at left right
  have cut := (h.own _ m _ m).mpr rfl
  have p := gateRead (S:=w.zones a.vacant k) (r:=(w.names a.vacant L k).1)
    (c:=(w.names a.vacant L k).2) (by rw [left,right]; exact cut)
  rw [left] at p
  exact p

theorem ownerAt (L : List Nat) (m : k ∈ w.cs) :
    Ports (w.zones a.vacant) w.cs (w.namesGate a.vacant L) k := by
  obtain ⟨r,c,_,_,on⟩ := h.gateway L m
  refine ⟨m,on,?_⟩
  intro j mj ne
  have ⟨p,q⟩ := h.proxy L m
  rw [r,c,Books.zones,Books.zones,p,q]
  exact Classical.byContradiction (fun e => ne ((h.own j mj k m).mp e))

theorem unvisited (m : k ∈ w.retained L) :
    (w.namesGate a.vacant L k).row = (w.link k).1 ∧
    (w.namesGate a.vacant L k).col = (w.link k).2 := by
  have z := (w.retainedAt L).mp m
  have g := h.gateway L z.1
  rw [g.1,g.2.1,Books.names,ite_eq_right z.2]
  exact ⟨rfl,rfl⟩

theorem visited [IntModule P] [LE P] [DecidableEq P] (m : k ∈ w.replacements L) :
    (w.namesGate a.vacant L k).row = (ParityBare.door a.vacant k).row ∧
    (w.namesGate a.vacant L k).col = (ParityBare.door a.vacant k).col := by
  have z := (w.replaceAt L).mp m
  have g := h.gateway L z.1
  rw [g.1,g.2.1,Books.names,ite_eq_left z.2.1]
  exact ⟨rfl,rfl⟩

theorem allocated [IntModule P] [LE P] [DecidableEq P] (nd : a.shelf.axes.Nodup) :
    let y := (w.replacements L).map (w.namesGate a.vacant L)
    (a.shelf.axes ++ (y.map Gate.col ++ y.map Gate.row)).Nodup := by
  have distinct : (w.replacements L).Nodup := ((List.reverse_perm _).nodup_iff.mpr h.unique).filter _
  have z := ParityBare.fresh (n:=a.vacant) nd (fun i mi => by
    have h : i < a.vacant := Desk.spareGt mi
    omega) distinct
  have read (f : Gate Nat → Nat)
      (same : ∀ k ∈ w.replacements L, f (w.namesGate a.vacant L k) = f (ParityBare.door a.vacant k)) :
      ((w.replacements L).map (w.namesGate a.vacant L)).map f =
        ((w.replacements L).map (ParityBare.door a.vacant)).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun k m => same k m)
  intro y
  unfold y
  rw [read Gate.col (fun _ m => (h.visited m).2),read Gate.row (fun _ m => (h.visited m).1)]
  exact z

#print axioms proxy
#print axioms gateway
#print axioms ownerAt
#print axioms unvisited
#print axioms visited
#print axioms allocated
end Network
end PortChart.Exit
