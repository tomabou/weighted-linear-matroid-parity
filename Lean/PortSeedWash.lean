import PortSeedFill

/-! The padding pass writes only previously vacant records. Even in
the largest possible rounding case they fit below the thirtieth bank
stride and the inherited controller and task remain unchanged. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (labels Trees Fixed)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open PortScanArena (Protected)
open PortRecordStart (Banks)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityPrice (Lex)
open PortRecordScale (width)
open PortRecordArena (Zone)
set_option maxHeartbeats 1800000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    {n R p m : Nat} {u : Input F P} {v : FiveScan.Task Nat Nat (Lex P) F}
    {xs ys : List Nat}

theorem Filled.space (hn : 0<n) :
    (area n R p).Q+12*(2^(area n R p).d)≤R+30*(64*n) := by
  change floor n R+12*width n+12*width n≤_
  have := (PortRecordScale.extent hn).2
  unfold floor;omega

theorem Filled.banks [LE P] [DecidableLE P]
    (f : Filled y z (area n R p) m) (lo : 101≤R)
    (h : Banks y n R p v trees) : Banks z n R p v trees := by
  have high : R≤floor n R := Nat.le_add_right _ _
  have q : floor n R≤(area n R p).Q := Nat.le_add_right _ _
  have e (i : Nat) (a : i<58 ∨ 97≤i ∧ i<floor n R) : z.index i=y.index i :=
    f.keep _ (by unfold fixed;omega) (.inl (by omega))
  have a : Fixed (floor n R) y z :=
    ⟨fun _ b=>e _ (by omega),fun i _=>congrFun f.val i,f.field,f.res⟩
  have b : Fixed R y z :=
    ⟨fun _ c=>e _ (by omega),fun i _=>congrFun f.val i,f.field,f.res⟩
  refine ⟨(e 23 (by omega)).trans h.pointer,(e 97 (by omega)).trans h.high,
    sameSenders h.send b,h.words.next b,fun r s => ⟨?_,(h.bank r s).exactOrder⟩⟩
  apply (h.bank r s).toStable.next a
  cases r <;> cases s <;> simp [PortRecordBank.start,PortRecordBank.top,floor] <;> omega

theorem Filled.board (f : Filled y z (area n R p) (xs.length+ys.length))
    (hn : 0<n) (lo : 101≤R) (h : Board y n R p xs ys) : Board z n R p xs ys := by
  have q : floor n R≤(area n R p).Q := Nat.le_add_right _ _
  have a : 101≤(area n R p).Q := by unfold floor at q;omega
  have e (i : Nat) (b : 100≤i) (c : i<(area n R p).Q+12*(xs.length+ys.length)) :=
    f.keep i (by unfold fixed;omega) (.inl c)
  have tail : (fun d r => z.index (cell R n d r))=(fun d r => y.index (cell R n d r)) :=
    funext fun d => funext fun r => e _ (cellHigh lo d r) (by have := cellLow (R:=R) hn d r;omega)
  refine ⟨h.cache.next (fun _ a b=>e _ a (by omega)),?_,h.capacity,h.bound⟩
  rw [tail]
  exact ⟨h.seeded.left.copy (fun _ l h=>e _ (by omega) (by omega)),
    h.seeded.right.copy (fun _ l h=>e _ (by omega) (by omega))⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

def count (prior : PortRosterBootPC.Ready t price D x) :=
  (labelsOf prior true).length+(labelsOf prior false).length

abbrev zone (_prior : PortRosterBootPC.Ready t price D x) :=
  area D.u.n (x.index 2) (base t D)

theorem Filled.protect (f : Filled y z (zone prior) m) (wide : 128≤header t) :
    Protected t D.u (x.index 2) y z := by
  have up := PortScanArena.band D.u.n (x.index 2)
  unfold physical at up
  have lim := Filled.space (R:=x.index 2) (p:=PortLaunch.Records.base t D) D.positive
  change (zone prior).Q+12*2^(zone prior).d≤x.index 2+30*(64*D.u.n) at lim
  have lo : x.index 2≤(zone prior).Q := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨?_,fun i _=>congrFun f.field i,fun i _ _=>congrFun f.val i,f.res⟩
  intro i l _ e
  exact f.keep _ (by unfold fixed;omega) (by omega)

theorem Filled.keepAll (f : Filled y z (zone prior) (count prior))
    (wide : 128≤header t) (h : Seeded prior y trees) : Seeded prior z trees := by
  have low := (ready h.toReady).low
  have v := h.chart
  have ar := h.arena
  have g := f.protect (prior:=prior) wide
  have b := f.banks low h.heap
  have lo : x.index 2≤(zone prior).Q := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨⟨g.arena ar,
    ⟨g.prepared ar v.first,g.prepared ar v.charged,g.session ar v.armed,v.zero,v.vacant,
      g.signed ar v.signed,?_⟩,b,(f.keep 27 (.inl (by decide)) (.inl (by omega))).trans h.first,
    by rw [f.keep 30 (.inl (by decide)) (.inl (by omega))];exact h.last⟩,
    f.board D.positive low h.board⟩
  intro i m
  have mem : i∈prior.toSorted.sample.shot.task.xs := prior.toSorted.sample.perm.symm.subset m
  obtain ⟨l,r,_⟩ := v.items i m
  exact ⟨l,r,b.words.read i mem⟩

#print axioms Filled.space
#print axioms Filled.banks
#print axioms Filled.board
#print axioms Filled.protect
#print axioms Filled.keepAll

end PortSeedPair
