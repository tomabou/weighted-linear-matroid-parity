import PortArmPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Derive both physical origins from the existing header and queue.
The +256N offset is literal repeated increment, never unit-cost addition. -/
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

open PortFreshBank (Space top)
open PortScanMeta (locate locateRun)

structure Quiet (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ (21<i ∧ i≠27) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem room (h : Arena tab u R x) :
    Range (queueBase tab u) (mark u.n R) (physical u.n) ∧ 49<R ∧
    positions tab u≤R ∧ mark u.n R+6*physical u.n≤PortScanArena.limit u.n R := by
  have e := PortFreshBank.before tab u
  have a := h.above
  unfold top at a
  have z := PortScanArena.location u.n R
  have b := PortRoster.bounds tab u
  unfold positions at e ⊢
  unfold physical at *
  exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

def address (t : Table) :=
  (locate t ;;ₚ block [.get 27 10] ;;ₚ PortRoster.prep t) ;;ₚ hop 27 1 256 ;;ₚ
    block [.mov 12 27,.lit 11 0]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem locateBase (sc : Scalars P) (h : Space tab u x) (a : Arena tab u R x) :
    ∃ y, Runs sc u (locate tab ;;ₚ block [.get 27 10] ;;ₚ PortRoster.prep tab) x y
       (165*physical u.n+62) ∧ Quiet x y ∧ y.index 27=R ∧
       y.index 10=queueBase tab u ∧ y.index 15=0 := by
  obtain ⟨b,e,m,loc⟩ := locateRun sc h
  have pos : 49<top tab u := by have := PortFreshBank.before tab u;unfold top;omega
  have read : b.index (b.index 10)=R := by
    rw [loc,m.same _ (by omega),a.first]
  let v := setI b 27 R
  have get : Runs sc u (block [.get 27 10]) b v 1 := by
    have eq : act sc b (.get 27 10)=v := by rw [act,read]
    have k := straight sc u b [.get 27 10]
    rw [after,eq] at k
    exact k
  have stay (i : Nat) (lo : i<10 ∨ (21<i ∧ i≠27)) : v.index i=x.index i :=
    (set_ne _ _ (by omega)).trans (m.same _ (by omega))
  have lo := PortFreshBank.before tab u
  have lay : PortRoster.Layout tab u v :=
    ⟨(stay _ (by omega)).trans h.dim,(stay _ (by omega)).trans h.pairs,h.small,
      by rw [stay _ (by omega)];exact h.room⟩
  obtain ⟨y,s,f,k⟩ := PortRoster.prepRun sc lay
  exact ⟨y,(e.seq (get.seq s)).mono (by unfold physical PortScanMeta.fee;omega),
    ⟨fun i h'=>(f.same _ (by omega)).trans (stay _ h'),f.field.trans m.field,
      f.val.trans m.val,f.res.trans m.res⟩,(f.same _ (by decide)).trans (set_eq _ _ _),
    k.left,k.cursor⟩

theorem addressRun (sc : Scalars P) (h : Space tab u x) (a : Arena tab u R x)
    (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (address tab) x y (424*physical u.n+66) ∧ Quiet x y ∧
      At y (queueBase tab u) (mark u.n R) (physical u.n) (x.index 22) (x.index 23)
        (x.index 26) 0 := by
  obtain ⟨v,e,m,r,p,l⟩ := locateBase sc h a
  have d : v.index 1=physical u.n := (m.keep 1 (by decide)).trans dim
  have s := hopRun sc u v 27 1 256 (by decide) (by decide) (by decide)
  rw [d] at s
  let z := jumped v 27 256 (physical u.n)
  let y := setI (setI z 12 (z.index 27)) 11 0
  have f : Runs sc u (block [.mov 12 27,.lit 11 0]) z y 2 := straight sc u z _
  have k (i : Nat) (a : i≠11) (b : i≠12) (c : i≠27) : y.index i=v.index i := by
    unfold y z jumped
    rw [set_ne _ _ a,set_ne _ _ b,set_ne _ _ a,set_ne _ _ c]
  have q : Quiet x y := ⟨fun i h'=>(k _ (by omega) (by omega) (by omega)).trans
    (m.keep i h'),m.field,m.val,m.res⟩
  refine ⟨y,?_,q,(k _ (by decide) (by decide) (by decide)).trans p,?_,rfl,
    (k _ (by decide) (by decide) (by decide)).trans l,(q.keep _ (by decide)).trans dim,
    q.keep _ (by decide),q.keep _ (by decide),q.keep _ (by decide)⟩
  · have cmd : address tab=((locate tab ;;ₚ block [.get 27 10] ;;ₚ PortRoster.prep tab) ;;ₚ
      hop 27 1 256 ;;ₚ block [.mov 12 27,.lit 11 0]) := by rfl
    rw [cmd]
    exact (e.seq (s.seq f)).mono (by omega)
  change z.index 27=_
  unfold z jumped
  rw [set_ne _ _ (by decide),set_eq,r,Nat.mul_comm (physical u.n) 256]
  rfl

#print axioms room
#print axioms locateBase
#print axioms addressRun
end PortArm
