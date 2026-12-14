import PortSeedReach

/-! Transport the certified search, record inverse words, full register
ABI and every frozen tree past the static lane initialization. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine
open PortChart hiding physical
open PortRecordBank (labels Trees Fixed)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open PortScanArena (order Protected)
open PortRecordStart (Banks Issued)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    {n R p : Nat} {u : Input F P} {v : FiveScan.Task Nat Nat (Lex P) F}

abbrev Frozen (n R : Nat) (y z : Ctrl F P) :=
  Frame y z (floor n R) (R+29*(64*n)) fixed

theorem Frame.lock (h : Frozen n R y z) (lo : 101≤R) (i : Nat)
    (m : i<58 ∨ i=97 ∨ 100≤i ∧ i<floor n R) : z.index i=y.index i :=
  h.keep i (by unfold fixed;omega) (by unfold floor at *;omega)

theorem Frame.locks (h : Frozen n R y z) (lo : 101≤R) :
    Fixed (floor n R) y z ∧ Fixed R y z := by
  have high : R≤floor n R := Nat.le_add_right _ _
  exact ⟨⟨fun _ m=>h.lock lo _ (by omega),fun i _=>congrFun h.val i,h.field,h.res⟩,
    ⟨fun _ m=>h.lock lo _ (by omega),fun i _=>congrFun h.val i,h.field,h.res⟩⟩

theorem Frame.protectedAt (h : Frozen u.n R y z) (wide : 128≤header t) :
    Protected t u R y z := by
  have up := PortScanArena.band u.n R
  unfold physical at up
  refine ⟨?_,fun i _=>congrFun h.field i,fun i _ _=>congrFun h.val i,h.res⟩
  intro i l _ e
  exact h.keep _ (by unfold fixed;omega) (by unfold floor;omega)

theorem sameSenders (a : Issued y R v) (f : Fixed R y z) : Issued z R v := by
  have lo := a.low
  have hi := a.high
  have first := a.mid
  have second := a.stop
  have eq := a.link
  have len := a.count
  have l := f.keep 27 (.inl (by decide))
  have m := f.keep 28 (.inl (by decide))
  have k := f.keep 29 (.inl (by decide))
  have r := f.keep 30 (.inl (by decide))
  refine ⟨by omega,by omega,?_,?_,?_,by omega,by omega,by omega,by omega⟩
  · rw [l];exact a.rows.copy (fun _ _ _=>f.keep _ (.inr (by omega)))
  · rw [k];exact a.cols.copy (fun _ _ _=>f.keep _ (.inr (by omega)))
  rw [l];exact a.data.copy (fun _ _ _=>f.keep _ (.inr (by omega)))

theorem sameBanks [LE P] [DecidableLE P] (f : Frozen n R y z)
    (lo : 101≤R) (h : Banks y n R p v trees) : Banks z n R p v trees := by
  obtain ⟨a,b⟩ := f.locks lo
  refine ⟨(f.lock lo 23 (.inl (by decide))).trans h.pointer,(f.lock lo 97 (.inr (.inl rfl))).trans h.high,
    sameSenders h.send b,h.words.next b,fun r s => ⟨?_,(h.bank r s).exactOrder⟩⟩
  apply (h.bank r s).toStable.next a
  cases r <;> cases s <;> simp [PortRecordBank.start,PortRecordBank.top,floor] <;> omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

theorem preserve (h : Ready prior y trees) (wide : 128≤header t)
    (f : Frozen D.u.n (x.index 2) y z) : Ready prior z trees := by
  have g := f.protectedAt (u:=D.u) wide
  have low := (ready h).low
  have v := h.chart
  have ar := h.arena
  refine ⟨g.arena ar,
    ⟨g.prepared ar v.first,g.prepared ar v.charged,g.session ar v.armed,v.zero,v.vacant,
      g.signed ar v.signed,?_⟩,sameBanks f low h.heap,(f.lock low 27 (.inl (by decide))).trans h.first,
    by rw [f.lock low 30 (.inl (by decide))];exact h.last⟩
  intro i m
  have mem : i∈prior.toSorted.sample.shot.task.xs := prior.toSorted.sample.perm.symm.subset m
  obtain ⟨l,r,_⟩ := v.items i m
  exact ⟨l,r,((sameBanks f low h.heap).words.read i mem)⟩

#print axioms Frame.lock
#print axioms Frame.locks
#print axioms Frame.protectedAt
#print axioms sameSenders
#print axioms sameBanks
#print axioms preserve

end PortSeedPair
