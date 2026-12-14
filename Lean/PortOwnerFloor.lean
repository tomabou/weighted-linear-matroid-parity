import PortOwnerNetwork
import PortChartGaugeChild
import BoardAtlasCore
/-! Direct-child disclosure table. Row number is always the *first raw axis* of a live gate; no numeric logical identifiers or recursively matching sets are visited by a release. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit.Reopen (Shell bud tip cabin cabin_iff injection)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityLayout ParityPeelPass ParityBud ParityBridge
variable {V C p : Nat} {g : Shelf F}

def layer (V N r : Nat) := V+6*(N*N)+N*r
def atlas (V N : Nat) := V+7*(N*N)
def index (R N : Nat) := R+298*N+2

structure Reveal (w : Books P) (k i p : Nat) : Prop where
  hit : ∀j,Child w j k→cabin w j i=true→p=1+bud w j
  origin : p≠0→∃j,Child w j k ∧ cabin w j i=true

structure Base (x : Ctrl F P) (N R V : Nat) : Prop where
  start : x.index (index R N)=atlas V N
  rows : ∀i<N,x.index (atlas V N+i)=layer V N i

structure Floor (x : Ctrl F P) (N R V : Nat) (w : Books P) : Prop extends Base x N R V where
  cells : ∀k∈w.cs,∀i<N,Reveal w k i (x.index (layer V N (w.link k).1+i))

theorem layer.low (V N i : Nat) : V≤layer V N i:=by unfold layer;omega
theorem layer.high (hi : i<N) (V : Nat) : layer V N i+N≤atlas V N := by
  have l:=Nat.mul_le_mul_left N hi
  rw [Nat.mul_succ] at l
  unfold layer atlas
  omega

theorem direction (w : Books P) (j : Nat) :
    bud w j=(w.link j).1 ∨ bud w j=(w.link j).2 := by
  unfold bud
  split <;>simp

variable [Field F] [DecidableEq F]

theorem disjoint (h : Shell u g w) (mi : i∈w.cs) (mj : j∈w.cs)
    (share : ((w.link i).1=(w.link j).1 ∨ (w.link i).1=(w.link j).2) ∨
             ((w.link i).2=(w.link j).1 ∨ (w.link i).2=(w.link j).2)) : i=j := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp h.grounded.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have rm := h.endsOf mi
  have rn := h.endsOf mj
  rw [h.layout.1,dr,Books.ds,List.map_map] at rd
  rw [h.layout.2,dc,Books.ds,List.map_map] at cd
  rcases share with (e|e)|(e|e)
  · exact injection rd mi mj e
  · exact False.elim (ne _ rm.1 _ rn.2 e)
  · exact False.elim (ne _ rn.1 _ rm.2 e.symm)
  exact injection cd mi mj e

theorem Reveal.child (p : Reveal w k (w.link j).1 i) (h : Shell u g w) (mj : j∈w.cs) :
    (i=1+(w.link j).1 ∨ i=1+(w.link j).2) ↔ Child w j k := by
  constructor
  · intro e
    obtain ⟨l,d,r⟩:=p.origin (by omega)
    have eq:=p.hit _ d r
    have sides:=direction w l
    have same : l=j := disjoint h d.key mj (by omega)
    exact same ▸ d
  · intro d
    have eq:=p.hit _ d (h.gateSide mj).1
    have sides:=direction w j
    omega

theorem Floor.child (b : Floor x N R V w) (h : Shell u g w)
    (mk : k∈w.cs) (mj : j∈w.cs) (bound : (w.link j).1<N) :
    (x.index (layer V N (w.link k).1+(w.link j).1)=1+(w.link j).1 ∨
     x.index (layer V N (w.link k).1+(w.link j).1)=1+(w.link j).2) ↔ Child w j k :=
  (b.cells k mk _ bound).child h mj

#print axioms Floor.child
#print axioms disjoint

end PortOwnerView

