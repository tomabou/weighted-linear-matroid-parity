import PortArmRetag
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One complete sweep over owners. The read guards access only
the two current physical cells; the write pointer is always bounded by
the number of already visited owner ids. -/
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

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}
open StencilPivotQueue (words)


def tailAt (T N : Nat) (ds : List Nat) := head T N+1+2*ds.length

structure Clean (T N : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ j,j<10 ∨ 21<j→j<bank T N ∨ last T N≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Clean.trans (h : Clean T N x y) (g : Clean T N y z) : Clean T N x z :=
  ⟨fun j a b=>(g.keep j a b).trans (h.keep j a b),
    g.field.trans h.field,g.val.trans h.val,g.res.trans h.res⟩

structure State (T N k i : Nat) (tag : Nat→Option Nat) (keys : List Nat) (seat : Option Nat)
    (x y : Ctrl F P) : Prop where
  loc : Ptr T N k i seat y
  cursor : y.index 14=tailAt T N (roster tag keys i)
  written : words (tape y) (head T N+1) (pairs (roster tag keys i))
  done : ∀ j,j<i→y.index (bank T N+j)=encode (next tag keys k seat j)
  pending : ∀ j,i≤j→j<N→y.index (bank T N+j)=encode (tag j)
  clean : Clean T N x y

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem tick (sc : Scalars P) (u : Input F P) (lo : 37≤T) (hi : i<N)
    (marks : Painted T N x keys) (st : State T N k i tag keys seat x y) :
    ∃ z, Runs sc u body y z 23 ∧ State T N k (i+1) tag keys seat x z := by
  let ds := roster tag keys i
  let end' := tailAt T N ds
  let o := pick tag keys i
  have front : head T N+1≤end' := Nat.le_add_right _ _
  have bound : end'+2*o.toList.length≤last T N := by
    have cap := PortChart.Exit.Sweeper.Evict.room tag keys i
    have le : o.toList.length≤1 := by cases o <;> simp
    unfold end' tailAt ds head last;omega
  have stable : 37≤owner T N i := by unfold owner;omega
  have stable' : 37≤bank T N+i := by unfold bank;omega
  have cap : bank T N+N=head T N := by unfold bank head;omega
  have low : 37≤end' := by omega
  let v := after sc y reads
  have get : Runs sc u (block reads) y v 2 := straight sc u y _
  have seen : Untouched y v 16 17 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j h
    simp [v,reads,after,act,setI,put,show j≠16 by omega,show j≠17 by omega]
  have vpos : Ptr T N k i seat v := st.loc.move (fun _ _ _ b c=>seen.same _ (by omega))
  have arm : v.index 16=(decide (i∈keys)).toNat := by
    change y.index (y.index 12)=_
    rw [st.loc.visitor,st.clean.keep _ (by omega) (by unfold owner bank;omega),marks _ hi]
  have mg : y.index (bank T N+i)=encode (tag i) := st.pending _ (Nat.le_refl _) hi
  have old : v.index 17=encode (tag i) := by
    change (setI y 16 (y.index (y.index 12))).index (y.index 13)=_
    rw [st.loc.label,set_ne _ _ (by omega),mg]
  have ptr : v.index 14=end' := st.cursor
  obtain ⟨q,r,h⟩ := sendRun sc u low ptr vpos.zero arm old
  have before (j : Nat) (a : j<end') (b : j≠14) (c : j≠17) : q.index j=v.index j :=
    h.keep j b c (.inl a)
  have qpos : Ptr T N k i seat q := vpos.move (fun _ p l _ m=>before _ (by omega) l m)
  have prior : q.index (bank T N+i)=encode (tag i) := by
    rw [before _ (by omega) (by omega) (by omega),seen.same _ (by omega),mg]
  have bit := (before 16 (by omega) (by decide) (by decide)).trans arm
  obtain ⟨w,e,hs⟩ := updateRun sc u qpos prior bit
  have wpos : Ptr T N k i seat w := qpos.move (fun _ p _ _ _=>hs.keep _ (by omega))
  obtain ⟨z,m,pos,step,endpt⟩ := bump sc u wpos
  have keep (j : Nat) (a : j<10 ∨ 21<j) (b : j≠bank T N+i) : z.index j=q.index j :=
    (step.same _ (by omega)).trans (hs.keep j b)
  have same (j : Nat) (a : j<10 ∨ 21<j) (b : j≠bank T N+i)
      (c : j<end' ∨ end'+2*o.toList.length≤j) : z.index j=y.index j :=
    (keep j a b).trans ((h.keep _ (by omega) (by omega) c).trans (seen.same _ (by omega)))
  refine ⟨z,get.seq (r.seq (e.seq m)),pos,?_,?_,?_,?_,?_,step.field.trans
    (hs.field.trans (h.field.trans st.clean.field)),step.val.trans (hs.val.trans (h.val.trans st.clean.val)),step.res.trans (hs.res.trans (h.res.trans st.clean.res))⟩
  · rw [endpt,hs.keep _ (by omega),h.ptr,extend]
    change end'+2*o.toList.length=tailAt T N (ds++o.toList)
    unfold end' tailAt;rw [List.length_append];omega
  · rw [extend]
    apply push
    · apply StencilPivotQueue.copy st.written
      intro j a' b'
      have below : j<end' := by
        unfold end' tailAt ds
        simpa only [pairs,List.length_map] using b'
      exact same _ (by omega) (by omega) (.inl below)
    intro d p
    change z.index end'=d ∧ z.index (end'+1)=d
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact h.wrote _ p
  · intro j hj
    by_cases eq : j=i
    · subst j;exact (step.same _ (by omega)).trans hs.eq
    have high : 37≤bank T N+j := by unfold bank;omega
    exact (same _ (by omega) (by omega) (by omega)).trans (st.done _ (by omega))
  · intro j l m
    exact (same _ (by omega) (by omega) (by omega)).trans (st.pending _ (by omega) m)
  intro j a b
  exact (same _ a (by omega) (by omega)).trans (st.clean.keep _ a b)

theorem sweepRun (sc : Scalars P) (u : Input F P) (lo : 37≤T)
    (marks : Painted T N x keys) (info : Tagged T N x tag)
    (start : Ptr T N k 0 seat x) (point : x.index 14=head T N+1) :
    ∃ y, Runs sc u program x y (N*25+1) ∧ State T N k N tag keys seat x y := by
  let I := fun i y=>State T N k i tag keys seat x y
  have init : I 0 x := ⟨start,point,True.intro,fun _ h=>by omega,fun j _=>info j,
    ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩⟩
  have step (i : Nat) (hi : i<N) (y : Ctrl F P) (st : I i y) :
      ¬test y (.le 1 15) ∧ ∃ z, Runs sc u body y z 23 ∧ I (i+1) z :=
    ⟨by rw [test,st.loc.size,st.loc.tick];omega,tick sc u lo hi marks st⟩
  have stop (y : Ctrl F P) (st : I N y) : test y (.le 1 15) := by
    rw [test,st.loc.size,st.loc.tick]
    exact Nat.le_refl _
  exact iterate I init step stop

#print axioms tick
#print axioms sweepRun
end Donor
end PortArm
