import ForestPrevious
import ForestMarketPorts

/-!
The live point and the dummy receiver of a normal contracted block
form a genuine tight parent edge, even after subsequent discoveries
and positive price movements. Also align the compressed block quotient
with the physical cut dictionary and current tight graph.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i k : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

theorem groupBlock (h : Readout c q) (hx : q.grouped x) :
    c.blockAt u x = slot u := ite_eq_left ((h.group _).mpr hx)

theorem interiorGroup (hx : q.interior x) : q.grouped x :=
  hx.imp_right (fun a => ⟨a.1,.inl a.2⟩)

theorem equalBlock (h : Readout c q) (e : x/2 = y/2) :
    c.blockAt u x = c.blockAt u y := by
  rw [Choice.blockAt,Choice.blockAt]
  have a := (h.group x).trans ((q.groupEq e).trans (h.group y).symm)
  split <;> split <;> grind

theorem separatedBlock (h : Readout c q) (d : c.blockAt u x ≠ c.blockAt u y) :
    q.between x y := by
  refine ⟨fun e => d (equalBlock h e),?_⟩
  rintro ⟨a,b⟩
  exact d ((groupBlock h a).trans (groupBlock h b).symm)

theorem sameCut (h : Readout c q) (m : k ∈ q.cs) (hx : q.area k x = true)
    (hy : q.area k y = true) : c.blockAt u x = c.blockAt u y := by
  rcases q.every.mp m with rfl|old
  · exact (groupBlock h (interiorGroup (q.inSlot.mp hx))).trans
      (groupBlock h (interiorGroup (q.inSlot.mp hy))).symm
  rw [q.oldZone old] at hx hy
  simp [S] at hx hy
  exact equalBlock h (hx.trans hy.symm)

theorem samePositive (h : Readout c q) {f : Nat → Prop}
    (m : (q.marketGraph s).pos f) (hx : f x) (hy : f y) :
    c.blockAt u x = c.blockAt u y := by
  obtain ⟨_,m,_,rfl⟩ := m
  exact sameCut h m hx hy

theorem reverseContact (e : (q.marketGraph s).edge x y) : (q.marketGraph s).edge y x := by
  refine ⟨e.1.symm,?_⟩
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm,e.2]

theorem outsidePort (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (m : q.Market s) (hx : q.interior x) (d : c.blockAt u x ≠ c.blockAt u y)
    (e : (q.marketGraph s).edge x y) : x ∈ s.R := by
  have out : ¬q.grouped y := fun f => (separatedBlock h d).2 ⟨interiorGroup hx,f⟩
  rcases ForestFirstPorts.contactPort v hx (fun g => out (interiorGroup g)) e.1 with
    live | ⟨np,rfl⟩
  · exact m.pattern.keep _ (.inl live)
  exact (out (q.outsideTip v np e.1)).elim

theorem parentContact (v : ParityPriceEvent.Valid u sc t)
    (pr : q.parent.map axis = some i) :
    q.between i (bud u) ∧ Touch q.table i (bud u) := by
  obtain ⟨r,pa,rfl⟩ := Option.map_eq_some_iff.mp pr
  rcases q.pivot with ⟨pn,_⟩|⟨a,g,pb,pg,out,_,nz⟩
  · rw [pa] at pn; contradiction
  rw [pa] at pb; cases pb
  have mr := ((plus u t.B z.h z.forest r.val).mp r.property).1
  have off := fresh mr
  refine ⟨⟨?_,?_⟩,?_⟩
  · change r.val/2 ≠ bud u / 2
    have : r.val/2 < slot u := List.mem_range.mp mr
    unfold bud tip slot at *
    omega
  · rintro ⟨a,_⟩
    exact (a.resolve_left out).2.elim off.1 off.2
  rcases nz with ⟨row,_,piv⟩|⟨_,_,piv⟩
  · left
    simp only [axis,table,pa,pg,ite_eq_left row,ParityInsert.create,Bool.false_eq_true,
      ↓reduceIte,ParityInsert.border,ite_eq_right off.1,ParityInsert.external,ForestLine.outside out]
    exact piv
  have col := (ParityPriceEvent.split u sc v _ _ piv).2.1
  right
  simp only [axis,table,pa,pg,ite_eq_right col,ParityInsert.create,↓reduceIte,ParityInsert.border,
    ite_eq_right off.1,ParityInsert.external,ForestLine.outside out,ParityProjection.turn]
  exact piv

theorem Chronicle.pivotHeight (ch : q.Chronicle c s)
    (pr : q.parent.map axis = some i) : s.h i + s.h (bud u) = 0 := by
  obtain ⟨r,pa,rfl⟩ := Option.map_eq_some_iff.mp pr
  have mr := ((plus u t.B z.h z.forest r.val).mp r.property).1
  induction ch with
  | seed _ h =>
    rw [startEq h]
    change q.reduced r.val + q.reduced (bud u) = 0
    rw [q.oldHeight mr]
    simp only [reduced,pa,ite_eq_right (show bud u ≠ tip u by unfold bud; omega)]
    grind
  | @dial s δ prev d ih =>
    have p := prev.market.pattern
    have a : q.duty (send s) s.L (axis r) = .plus :=
      q.plusAt.mpr (.inl (p.keep _ (.inr r.property)))
    have b := p.bud
    rw [vertex,ite_eq_right q.budOff] at b
    change move _ (s.h (axis r)) δ + move _ (s.h (bud u)) δ = 0
    rw [a,b,move,move]
    grind
  | attach _ _ _ ih => exact ih

theorem Chronicle.pivot (ch : q.Chronicle c s) (v : ParityPriceEvent.Valid u sc t)
    (h : Readout c q) (pr : c.parent = some i) :
    (q.marketGraph s).edge i (bud u) := by
  rw [h.parent] at pr
  obtain ⟨d,nz⟩ := parentContact v pr
  refine ⟨nz,?_⟩
  have := ch.market.geometry d
  have := ch.pivotHeight pr
  grind

#print axioms groupBlock
#print axioms interiorGroup
#print axioms equalBlock
#print axioms separatedBlock
#print axioms sameCut
#print axioms samePositive
#print axioms reverseContact
#print axioms outsidePort
#print axioms parentContact
#print axioms Chronicle.pivotHeight
#print axioms Chronicle.pivot

end ForestLine.Post
