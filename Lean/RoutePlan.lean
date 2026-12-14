import RouteDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Classify every dummy endpoint only once the meeting and both arms are known.
The input panel need not predict the stay/retire partition. The same fit
works even if there are many old dummy pairs.
-/
namespace RoutePlan
open Lean.Grind ParityExplore ParitySenderTrack ParitySenderPair ParityCode
  ParityLayout ParityBridge ParityBare ParityCollision ParityPad ParitySenderClose
  ParityConnectLabels
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {u : Input F P} {p : Panel F Q} {i j : Nat} {L : List Nat}

def d (p : Panel F Q) (L : List Nat) := stay (p.D++p.U) L
def e (p : Panel F Q) (L : List Nat) := stay (p.E++p.W) L
def r (p : Panel F Q) (L : List Nat) := take (p.D++p.U) L
def c (p : Panel F Q) (L : List Nat) := take (p.E++p.W) L

theorem rows (p : Panel F Q) (L : List Nat) : (p.D++p.U).Perm (d p L ++ r p L) :=
  split _ _
theorem cols (p : Panel F Q) (L : List Nat) : (p.E++p.W).Perm (e p L ++ c p L) :=
  split _ _

theorem order (p : Panel F Q) (L : List Nat) :
    (axis p).Perm ((p.B++p.N)++(d p L++e p L)++(r p L++c p L)) := by
  have a := (rows p L).append (cols p L)
  have b := a.trans (grouping _ _ _ _)
  rw [List.append_assoc (p.B++p.N)]
  exact (grouping _ _ _ _).trans (b.append_left _)

theorem labels {J T : List Nat} (balance : (r p L).length = (c p L).length)
    (space : (axis p ++ (J++T)).Nodup) :
    Layout p.B p.N (swap p.B p.N L) (swap p.N p.B L) (d p L) (e p L) (r p L) (c p L)
      J T (stay p.B L) (take p.B L) (take p.N L) :=
  ⟨split _ _, .refl _, live _ _ _, fun _ m => (List.mem_filter.mp m).1, balance,
   ((order p L).append_right _).nodup_iff.mp space⟩

theorem represents (v : Valid u p) (L : List Nat) :
    Represents (matrix u) u.rows p.B p.N (d p L ++ r p L) (e p L ++ c p L) p.M p.K :=
  ParityInsert.permute v.rep (rows _ _) (cols _ _)

variable [DecidableEq F] [DecidableEq Q] (v : Valid u p)
  (f : meet p = some (i,j)) (diff : root p.units i ≠ root p.units j)
include v f diff

theorem onAxis : path p.atlas i j ⊆ axis p := by
  have h := ParitySenderScan.found _ _ (dis v) f
  obtain ⟨_,m,t,_⟩ := ap3 h.1.2.1 h.1.2.2 diff h.2.1 v.loc
  intro x hx
  exact (RouteDual.endpoints (p:=p) ((p.dual.edge x (m x)).mp (t.edge x hx)).1).1

theorem partition :
    let L := path p.atlas i j
    L.Perm ((take p.B L ++ r p L) ++ (take p.N L ++ c p L)) := by
  have h := ParitySenderScan.found _ _ (dis v) f
  have nd := (ap3 h.1.2.1 h.1.2.2 diff h.2.1 v.loc).1
  have a := ParityBare.parts (B:=X p) (N:=Y p) (onAxis v f diff) v.nd nd
  simpa only [r,c,X,Y,take,List.filter_append] using a

theorem hit :
    let L := path p.atlas i j
    Hit p.atlas i j p.B (lines u) (take p.B L) (r p L) (take p.N L) (c p L) := by
  have h := ParitySenderScan.found _ _ (dis v) f
  exact ⟨h.1.2.1,h.1.2.2,diff,h.2.1,v.loc,v.marks,v.real,partition v f diff⟩

#print axioms rows
#print axioms cols
#print axioms order
#print axioms labels
#print axioms represents
#print axioms onAxis
#print axioms partition
#print axioms hit
end RoutePlan
