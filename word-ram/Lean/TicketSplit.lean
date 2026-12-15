import QuadTicket
import ParityBare

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The immediate contraction is a leaf. Its two dummy coordinates
occur precisely on arms ending at its child. Splitting the auxiliary
axes after choosing the path therefore retires one row and one column
together, or neither. -/
namespace TicketSplit
open Lean.Grind ParityCode ParityBud ParityGuard ParityCollision ParityExplore
  ParitySenderTrack ParitySenderPair ImmReady

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (k : Packet.Ticket u sc)

theorem outlet {x : Nat} (s : k.p.g.role x = .plus) :
    T u ∈ k.p.atlas.J x ↔ x = ImmData.child k.z := by
  have h := ParityGrowth.live u _ _ _ _ (QuadTicket.sender k s)
  have ne : T u ≠ x := fun e => fresh u x (.inl e.symm) h
  rw [k.hit.outlet,ImmAtlas.output]
  split <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false,true_or]

theorem tip {v x : Nat} {xs : List Nat} (h : Way k.p.units v xs x) :
    T u ∈ arm k.p.atlas v xs ↔ x = ImmData.child k.z := by
  induction h with
  | last s => simpa [arm,tail] using outlet k s
  | @next v w ws x sw par _ ih =>
    have sv := (k.p.units.parent _ _ sw par).1
    have d := ImmData.actual u sc k.h.1 k.h.2.2.2 k.m
    rw [k.hit.prev] at par
    have a : v ≠ ImmData.child k.z := by
      intro e
      exact (ImmData.leaf u sc k.h.1 k.h.2.2.2 k.h.2.2.1 d _).1
        (par.trans (congrArg some e))
    have b : T u ∉ k.p.atlas.I w := by
      rw [k.hit.inlet,ImmAtlas.input]
      split
      · simp only [List.mem_singleton,T,D]
        omega
      · rw [QuadTicket.block k sw] at par
        obtain ⟨hk,_,eq,_⟩ := k.h.2.2.2.law.ok _ _ par
        have m := (ParityGrowth.live_iff u _).mpr (eq.symm ▸ hk)
        exact fun e => fresh u _ (.inl (List.mem_singleton.mp e).symm) m
    rw [arm,tail_step,List.mem_append,List.mem_append,outlet k sv,ih]
    simp [a,b]

theorem used {i j : Nat} (f : meet k.p = some (i,j)) :
    T u ∈ path k.p.atlas i j ↔ i = ImmData.child k.z ∨ j = ImmData.child k.z := by
  obtain ⟨⟨_,si,sj⟩,_,_⟩ := ParitySenderScan.found _ _ (dis k.hit.valid) f
  exact List.mem_append.trans (or_congr (tip k (generated k.p.units si).2)
    (tip k (generated k.p.units sj).2))

theorem counts {i j : Nat} (f : meet k.p = some (i,j)) :
    let n := if i = ImmData.child k.z ∨ j = ImmData.child k.z then 1 else 0
    (ParityBare.take (k.p.D ++ k.p.U) (path k.p.atlas i j)).length = n ∧
    (ParityBare.take (k.p.E ++ k.p.W) (path k.p.atlas i j)).length = n := by
  have ht := used k f
  have hd := (QuadTicket.paired k f).1.trans ht
  rw [k.hit.rowSlot,k.hit.colSlot,k.hit.pending.1,k.hit.pending.2]
  unfold ImmBuild.row ImmBuild.col
  by_cases a : ImmData.parent k.z ∈ k.t.B <;> by_cases h : i = ImmData.child k.z ∨ j = ImmData.child k.z <;>
    simp [ParityBare.take,a,hd,ht,h]

theorem balance {i j : Nat} (f : meet k.p = some (i,j)) :
    (ParityBare.take (k.p.D ++ k.p.U) (path k.p.atlas i j)).length =
    (ParityBare.take (k.p.E ++ k.p.W) (path k.p.atlas i j)).length :=
  (counts k f).1.trans (counts k f).2.symm

theorem retire {i j : Nat} (f : meet k.p = some (i,j))
    (uses : i = ImmData.child k.z ∨ j = ImmData.child k.z) :
    (ParityBare.take (k.p.D ++ k.p.U) (path k.p.atlas i j)).length = 1 ∧
    (ParityBare.take (k.p.E ++ k.p.W) (path k.p.atlas i j)).length = 1 := by
  simpa only [if_pos uses] using counts k f

theorem stays {i j : Nat} (f : meet k.p = some (i,j)) :
    let touch := i = ImmData.child k.z ∨ j = ImmData.child k.z
    ParityBare.stay (k.p.D ++ k.p.U) (path k.p.atlas i j) = (if touch then [] else k.p.D) ∧
    ParityBare.stay (k.p.E ++ k.p.W) (path k.p.atlas i j) = (if touch then [] else k.p.E) ∧
    ParityBare.take (k.p.D ++ k.p.U) (path k.p.atlas i j) = (if touch then k.p.D else []) ∧
    ParityBare.take (k.p.E ++ k.p.W) (path k.p.atlas i j) = (if touch then k.p.E else []) := by
  have ht := used k f
  have hd := (QuadTicket.paired k f).1.trans ht
  rw [k.hit.rowSlot,k.hit.colSlot,k.hit.pending.1,k.hit.pending.2]
  unfold ImmBuild.row ImmBuild.col
  by_cases a : ImmData.parent k.z ∈ k.t.B <;> by_cases h : i = ImmData.child k.z ∨ j = ImmData.child k.z <;>
    simp [ParityBare.stay,ParityBare.take,a,hd,ht,h]

theorem recombine {i j : Nat} (f : meet k.p = some (i,j)) :
    let l := path k.p.atlas i j
    ParityBare.stay (k.p.D ++ k.p.U) l ++ ParityBare.take (k.p.D ++ k.p.U) l = k.p.D ++ k.p.U ∧
    ParityBare.stay (k.p.E ++ k.p.W) l ++ ParityBare.take (k.p.E ++ k.p.W) l = k.p.E ++ k.p.W := by
  obtain ⟨a,b,c,d⟩ := stays k f
  dsimp only
  rw [a,b,c,d,k.hit.pending.1,k.hit.pending.2]
  split <;> simp

#print axioms outlet
#print axioms tip
#print axioms used
#print axioms counts
#print axioms balance
#print axioms retire
#print axioms stays
#print axioms recombine
end TicketSplit
