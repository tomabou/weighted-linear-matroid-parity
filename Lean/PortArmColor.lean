import PortArmBrush
import PortArmClear
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Total mask correctness for pointer-derived stacks, including the
empty-arm and multiple-outlet forks. -/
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

theorem layout (s : Book P) (w : Cutout) (ne : 0<w.xs.length+w.ys.length) (j : Nat) :
    j∈((w.xs.map s.g.block)++((w.ys.map s.g.block)++[s.tipKey w])) ↔ j∈w.keys s.g.block := by
  by_cases eq : w.i=w.j
  · let zs := w.xs.map s.g.block ++ (w.ys.map s.g.block).reverse
    have k : w.keys s.g.block=zs := by simp [Cutout.keys,eq,zs]
    have n : zs≠[] := by
      intro h
      have e : zs.length=0 := by rw [h];rfl
      simp only [zs,List.length_append,List.length_map,List.length_reverse] at e
      omega
    have m : s.tipKey w ∈ zs := by
      rw [Book.tipKey,Cutout.leader,k]
      cases hz : zs with
      | nil => exact False.elim (n hz)
      | cons => simp
    have iff : j∈zs ↔ j∈w.xs.map s.g.block ∨ j∈w.ys.map s.g.block := by simp [zs]
    rw [k,List.mem_append,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>by rcases h with a|(b|rfl);exact iff.mpr (.inl a);exact iff.mpr (.inr b);exact m,
      fun h=>by rcases iff.mp h with a|b;exact .inl a;exact .inr (.inl b)⟩
  · simp only [Book.tipKey,Cutout.leader,Cutout.keys,if_neg eq,List.map_append,List.map_reverse,
      List.mem_append,List.mem_cons,List.mem_reverse]
    simp only [List.headD_cons]
    grind


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

structure Result (T N : Nat) (x : Ctrl F P) (s : Book P) (w : Cutout) : Prop where
  arms : Marked T N x s w
  parent : x.index 24=PortRoster.Stem.encode (s.before w)
  gate : x.index 25=s.mouth w

theorem colorRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (d : Directory T N x s) (clear : Painted T N x []) (ok : Sound N s w)
    (left : View T N x 12 13 w.xs) (right : View T N x 14 15 w.ys) (input : Inlet T N x s w) :
    ∃ y, Runs sc u color x y (96*N+10) ∧ Scratch T N x y ∧ Result T N y s w := by
  obtain ⟨v,e,m,h⟩ := brushRun sc u low d left (by decide)
  have right' := m.view low right (by decide) (by decide) (by decide)
  obtain ⟨z,f,n,g⟩ := brushRun sc u low (m.directory low d) right' (by decide)
  have v' := (m.trans n).inlet low input
  obtain ⟨y,p,k,t⟩ := dabRun sc u low v'.leader v'.root
  have res := k.inlet low v'
  have mark := ((h.concat (g.concat t)).change (layout s w ok.nonempty)).start clear
  have stay := (m.trans n).trans k
  exact ⟨y,(e.seq (f.seq p)).mono (by omega),stay,
    ⟨stay.directory low d,mark,res.root,res.leader,res.previous⟩,res.parent,res.gate⟩

theorem finalRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (d : Directory T N x s) (clear : Painted T N x [])
    (ok : Sound N s w) (c : Cursor T N x w) :
    ∃ y, Runs sc u (recover ;;ₚ color) x y (96*N+28) ∧
      Keep x y 10 36 T (limit T N) ∧ Result T N y s w := by
  obtain ⟨v,e,m,h⟩ := recoverRun sc u low d ok c
  have l := c.left.lo
  have r := c.right.lo
  unfold limit at l r
  have a := c.left.move (y:=v) (m.same _ (by decide)) (m.same _ (by decide))
    (fun i h _=>m.same _ (by omega))
  have b := c.right.move (y:=v) (m.same _ (by decide)) (m.same _ (by decide))
    (fun i h _=>m.same _ (by omega))
  have dv := d.copy (y:=v) (fun _ j _=>m.same _ (by omega))
  have clr : Painted T N v [] :=
    fun j l=>(m.same _ (by unfold owner;omega)).trans (clear j l)
  obtain ⟨y,f,n,res⟩ := colorRun sc u low dv clr ok a b h
  have p : Keep x v 10 36 T (limit T N) := Keep.small m (by decide) (by decide) _ _
  exact ⟨y,(e.seq f).mono (by omega),
    p.trans (n.keep.span (by decide) (by decide) (by omega) (by omega)),res⟩

#print axioms finalRun
end Stack
end PortArm
