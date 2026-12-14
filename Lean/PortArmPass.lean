import PortArmShift
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Processing slots in increasing address order means no old slot
pointer or arm mark is read after being overwritten. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

theorem At.adjust (h : At x A T N t b L i) (a : Untouched x y 13 14) :
    At y A T N t b L i :=
  ⟨(a.same _ (by decide)).trans h.addr,(a.same _ (by decide)).trans h.ptr,
    (a.same _ (by decide)).trans h.zero,(a.same _ (by decide)).trans h.label,
    (a.same _ (by decide)).trans h.dim,(a.same _ (by decide)).trans h.tip,
    (a.same _ (by decide)).trans h.bud,(a.same _ (by decide)).trans h.leader⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem one (sc : Scalars P) (u : Input F P) (lay : Range A T N)
    (v : Supply x T N f g) (hi : i<N) (st : State x y A T N t b L i f g) :
    ∃ z, Runs sc u body y z 17 ∧ State x z A T N t b L (i+1) f g := by
  have low := lay.low
  have sep := lay.apart
  let w := after sc y fetch
  have r : Runs sc u (block fetch) y w 2 := straight sc u y _
  have k : Untouched y w 13 14 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j hj
    simp [w,fetch,after,act,setI,put,show j≠13 by omega,show j≠14 by omega]
  have tall := v.high i hi
  unfold slot at tall
  have rd : w.index 13=f i := by
    change y.index (y.index 12)=_
    rw [st.pos.ptr,st.frame.keep _ (by unfold slot;omega) (by unfold slot;omega)
      (.inr (Nat.le_refl _)),v.ptr _ hi]
  have bit : w.index 14=(g i).toNat := by
    change (setI y 13 (w.index 13)).index (w.index 13)=_
    rw [rd,set_ne _ _ (by omega),st.frame.keep _ (by omega) (by omega)
      (by unfold slot;omega),v.bits _ hi]
  obtain ⟨a,e,m,l',b'⟩ := select sc u (st.pos.adjust k) rd bit
  obtain ⟨z,p,d,l,h,o⟩ := putRun sc u ((st.pos.adjust k).adjust m) lay hi
  have a' : Put y z A T i := by
    refine ⟨?_,d.field.trans (m.field.trans k.field),d.val.trans (m.val.trans k.val),
      d.res.trans (m.res.trans k.res)⟩
    intro j r h b
    exact (d.keep j r h b).trans ((m.same _ (by omega)).trans (k.same _ (by omega)))
  refine ⟨z,r.seq (e.seq p),l,a'.push st.frame lay hi,?_,?_⟩
  · intro j hj
    by_cases eq : j=i
    · subst j;exact h.trans b'
    exact (a'.keep _ (by omega) (by omega) (by unfold slot;omega)).trans (st.masks _ (by omega))
  intro j hj
  by_cases eq : j=i
  · subst j;exact o.trans l'
  exact (a'.keep _ (by unfold slot;omega) (by unfold slot;omega)
    (by unfold slot;omega)).trans (st.owners _ (by omega))

theorem run (sc : Scalars P) (u : Input F P) (lay : Range A T N)
    (h : Supply x T N f g) (s : At x A T N t b L 0) :
    ∃ y, Runs sc u sweep x y (N*19+1) ∧ State x y A T N t b L N f g := by
  let I := fun i y=>State x y A T N t b L i f g
  have start : I 0 x := ⟨s,Frame.refl _ _ _,fun _ h=>by omega,fun _ h=>by omega⟩
  have step (i : Nat) (hi : i<N) (y : Ctrl F P) (st : I i y) :
      ¬test y (.le 1 15) ∧ ∃ z, Runs sc u body y z 17 ∧ I (i+1) z :=
    ⟨by rw [test,st.pos.dim,st.pos.label];omega,one sc u lay h hi st⟩
  have stop (y : Ctrl F P) (st : I N y) : test y (.le 1 15) := by
    rw [test,st.pos.dim,st.pos.label]
    exact Nat.le_refl _
  exact iterate I start step stop

#print axioms one
#print axioms run
end PortArm
