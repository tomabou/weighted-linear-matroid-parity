import PortEpochStripeTrail

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

theorem prepend (h : Strip t u R k xs x) (pos : 0<u.n) (lo : 128≤R) (cap : k<4)
    (right : x.index (headAt u.n R k+1)=slab u.n R (k+1))
    (room : xs.length<physical u.n) (sc : Scalars P)
    (start : Entry x (headAt u.n R k) i (bank u.n R+i) (ptr (queueBase t u) i)) :
    ∃ y,Runs sc u (block lodge) x y 10 ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      Strip t u R k (i::xs) y ∧
      y.index (headAt u.n R k+1)=slab u.n R (k+1) ∧
      (∀ j, j≠44→ j<base u.n R ∨ output u.n R≤j → y.index j=x.index j) ∧
      (∀ k' ys,k'<4→k'≠k→Strip t u R k' ys x→Strip t u R k' ys y) ∧
      (∀ k',k'<4→y.index (headAt u.n R k'+1)=x.index (headAt u.n R k'+1)) := by
  have al := h.size
  rw [headAt] at right
  obtain ⟨beg,fin⟩ := slabBounds (R:=R) pos cap
  let b := x.index (base u.n R+2*k)-3
  have step : slab u.n R (k+1)=slab u.n R k+3*physical u.n := by
    rw [slab,slab,Nat.mul_add,Nat.mul_one];omega
  have b₀ : slab u.n R k≤b := by unfold b;omega
  have old : x.index (base u.n R+2*k)=b+3 := by unfold b;omega
  have low : 96<base u.n R := by unfold base;omega
  unfold headAt at start
  obtain ⟨y,r,w⟩ := lodgeRun sc u start old (by omega) (by omega)
  have outside : ∀ j, j≠44→ j<base u.n R ∨ output u.n R≤j → y.index j=x.index j := by
    intro j ne big
    exact w.keep _ ne (by omega) (by omega)
  have last : ∀ k',k'<4→y.index (headAt u.n R k'+1)=x.index (headAt u.n R k'+1) := by
    intro k' bound
    unfold headAt
    exact w.keep _ (by omega) (by omega) (by omega)
  have side := (last k cap).trans right
  refine ⟨y,r,w.field,w.val,w.res,⟨?_,Nat.le_of_eq side,?_,?_⟩,
    side,outside,?_,last⟩
  · exact w.written.symm ▸ b₀
  · rw [w.written,List.length_cons];change y.index (headAt u.n R k+1)=_
    rw [side];omega
  · rw [w.written,stream,List.flatMap_cons]
    apply Block.join w.block
    change Block y.index (b+3) (stream t u R xs)
    rw [←old]
    exact h.block.copy (fun j m _=>w.keep _ (by omega) (by omega) (by omega))
  intro k' ys cap' ne g
  have a := w.keep (base u.n R+2*k') (by omega) (by omega) (by omega)
  have a' := last k' cap'
  unfold headAt at a'
  refine ⟨a.symm ▸ g.low,a'.symm ▸ g.high,by rw [a,a',g.size],?_⟩
  rw [a]
  apply g.block.copy
  rw [len]
  intro j m n
  have gl := g.low
  have gh := g.high
  have gs := g.size
  obtain ⟨l,r⟩ := slabBounds (R:=R) pos cap'
  refine w.keep j (by omega) (by omega) ?_
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have le : slab u.n R (k'+1)≤slab u.n R k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
    omega
  have le : slab u.n R (k+1)≤slab u.n R k' :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ gt) _
  omega


theorem addRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (s : Full t u R k xs x) (room : xs.length<physical u.n)
    (entry : Entry x (headAt u.n R k) i (bank u.n R+i) (ptr (queueBase t u) i)) :
    ∃ y, Runs sc u (block lodge) x y 10 ∧ Trail t u R k x y ∧
      Full t u R k (i::xs) y ∧ y.index 22=x.index 22 ∧ y.index 23=x.index 23 := by
  obtain ⟨y,r,f,v,e,m,z,keep,other,ends⟩:=prepend s.toStrip b.pos b.floor bound s.right room sc entry
  have lo:=b.low
  refine ⟨y,r,⟨fun l q=>keep l (by unfold safe at q;omega),?_,f,v,e⟩,⟨m,z⟩,
    keep _ (by omega) (by omega),keep _ (by omega) (by omega)⟩
  intro l ys small ne g
  exact ⟨other _ _ small ne g.toStrip,(ends _ small).trans g.right⟩
#print axioms addRun
end PortStrips.Restart

