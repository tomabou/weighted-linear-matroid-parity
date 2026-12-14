import LocalContinue
/-! A birth clears every edge from the chosen external sender into the whole selected block, in either orientation. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {B N : List Nat} {i : Nat}

theorem clearRow {U : Nat → Bool} {A : Nat → Nat → F} {r g R C : Nat}
    (nz : A r g ≠ 0) (out : U r = false) (inR : U R = true)
    (outC : U C = false) (h : U i = true) :
    ParityInsert.create false U U A r g R C r i = 0 := by
  have nr : r ≠ R := by grind
  have nc : i ≠ C := by grind
  simp only [ParityInsert.create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,
    ite_eq_right nr,ite_eq_right nc,ParityInsert.alpha,ParityInsert.external,h,out,
    Field.div_eq_mul_inv]
  have cancel := Field.mul_inv_cancel nz
  grind

variable [DecidableEq F] [DecidableEq P] (e : Entrance s rs H d)
theorem clear (p : (ends s.w.G).Perm (B++N)) (a : Axis s B N)
    (h : (result e).w.S (key s) i = true) : ¬Touch (result e).M e.r i := by
  have out : (base e).w.S (key s) e.r = false :=
    (oldAt e (inPanel e.work.active.valid e.link).1).trans e.outside
  have split := (legal e).split
  have m := pivot e
  have nd := List.nodup_append.mp ((RebuildRep.concat (s:=result e) p).nodup_iff.mpr
    (result e).w.labels)
  have ax := supports e a
  have ax0 : Axis (base e) B N := LocalReserve.axis a
  change (base e).w.S (key s) i = true at h
  cases hr : (base e).w.S (key s) (R (base e) (key s))
  · have hc : (base e).w.S (key s) (C (base e) (key s)) = true := by grind
    simp only [hr,Bool.false_eq_true,↓reduceIte] at m
    have ap := grow (ext e).toExt (ax0 _ _ m)
    rintro (l|r)
    · exact nd.2.2 _ (ax _ _ l).1 _ ap.2 rfl
    apply r
    change createMatrix (base e) (key s) e.r e.g i e.r = 0
    rw [createMatrix,hr,Bool.not_false,ParityInsert.transpose]
    exact clearRow (A:=ParityProjection.turn (base e).M) (g:=e.g) m out hc hr h
  have hc : (base e).w.S (key s) (C (base e) (key s)) = false := by grind
  simp only [hr,↓reduceIte] at m
  have ap := grow (ext e).toExt (ax0 _ _ m)
  rintro (l|r)
  · apply l
    change createMatrix (base e) (key s) e.r e.g e.r i = 0
    rw [createMatrix,hr,Bool.not_true]
    exact clearRow m out hr hc h
  exact nd.2.2 _ ap.1 _ (ax _ _ r).2 rfl

theorem oldTip (m : J ∈ s.w.keys) : tip (result e).w J = tip s.w J := by
  change (if cuts s H (portion e) (up e) J (wires s J).1 then (wires s J).1
    else (wires s J).2) = _
  rw [oldWire m,LocalReserve.old m (LocalReserve.left m)]
  rfl

theorem oldBud (m : J ∈ s.w.keys) : bud (result e).w J = bud s.w J := by
  change (if cuts s H (portion e) (up e) J (wires s J).1 then (wires s J).2
    else (wires s J).1) = _
  rw [oldWire m,LocalReserve.old m (LocalReserve.left m)]
  rfl

#print axioms clearRow
#print axioms clear
#print axioms oldTip
#print axioms oldBud

end LocalSplice
