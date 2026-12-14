import PortArmColor
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! No arm lists appear in the machine interface: only two raw endpoint
registers, the owner directory, the ordinary size and origin registers. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

variable {w : Cutout}
def draw := clear ;;ₚ duo ;;ₚ reduce ;;ₚ recover ;;ₚ color


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem drawRaw (sc : Scalars P) (u : Input F P)
    (low : 36<T) (base : x.index 12=T) (dim : x.index 1=N)
    (dir : Directory T N x s) (i₀ : x.index 30=a) (j₀ : x.index 31=b)
    (sm : a<N) (sn : b<N) (one : Journey s N a (i::xs)) (two : Journey s N b (j::ys))
    (ok : Sound N s (trim s.g.block i j xs ys)) :
    ∃ y, Runs sc u draw x y (173*N+69) ∧ Keep x y 10 36 T (T+8*N) ∧
       Result T N y s (trim s.g.block i j xs ys) := by
  obtain ⟨v,e,m,z⟩ := clearRun sc u low base dim
  have reg (j : Nat) (b : j<11 ∨ 11<j ∧ j<18 ∨ 23<j) (a : j≤36) : v.index j=x.index j :=
    m.same _ b (by intro k h;unfold owner;omega)
  have dir' := m.directory low dir
  obtain ⟨w,f,n,c,flag⟩ := duoRun sc u low
      ((reg _ (by decide) (by decide)).trans base) ((reg _ (by decide) (by decide)).trans dim)
      dir' ((reg _ (by decide) (by decide)).trans i₀) ((reg _ (by decide) (by decide)).trans j₀)
      sm sn one two
  have wd := n.directory low (Nat.le_refl _) dir'
  obtain ⟨mid,g,p,before⟩ := reduceRun sc u low wd c flag
  have md := wd.copy (y:=mid) (fun _ l _=>p.same _ (by omega))
  have mz : Painted T N mid [] :=
    fun k h=>(p.same _ (by unfold owner;omega)).trans
      ((n.same _ (by unfold owner;omega) (by unfold owner limit;omega)).trans (z k h))
  obtain ⟨y,l,r,res⟩ := finalRun sc u low md mz ok before
  have len := one.size
  rw [List.length_cons] at len
  have k : limit T N≤T+8*N := by unfold limit;omega
  have lo : T≤limit T N := Nat.le_add_right _ _
  have o : Keep x v 10 36 T (T+8*N) := m.keep.span (by decide) (by decide) (by omega) k
  have a : Keep w mid 10 36 T (T+8*N) := Keep.small p (by decide) (by decide) _ _
  exact ⟨y,(e.seq (f.seq (g.seq l))).mono (by omega),
    ((o.trans (n.span (by decide) (by decide) lo (by omega))).trans a).trans
      (r.span (by decide) (by decide) (by omega) k),res⟩

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {d : Desk F P} {sc : Scalars P}

theorem drawRun (u : Input F P) (live : d.LiveState sc)
    (hit : d.meet=some (i,j)) (same : d.ancestorAt i=d.ancestorAt j)
    (fit : ∀ l∈d.shelf.axes,l<N) (low : 36<T) (base : x.index 12=T) (dim : x.index 1=N)
    (dir : Directory T N x d.s) (i₀ : x.index 30=i) (j₀ : x.index 31=j) :
    ∃ y, Runs sc u draw x y (173*N+69) ∧ Keep x y 10 36 T (T+8*N) ∧
       Result T N y d.s (d.indexedFork i j) := by
  obtain ⟨_,mi,mj⟩ := (live.found hit).1
  have fork := live.forkRead hit same
  have ok : Sound N d.s (d.indexedFork i j) :=
    ⟨fork.nonempty,fork.root.2.2,fun k h=>fit _ (live.live (fork.incoming h).1)⟩
  exact drawRaw sc u low base dim dir i₀ j₀ (fit _ (live.live mi)) (fit _ (live.live mj))
    (journey live fit mi) (journey live fit mj) ok

#print axioms drawRun
end Stack
end PortArm
