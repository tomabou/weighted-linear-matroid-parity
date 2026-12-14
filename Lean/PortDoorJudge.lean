import PortDoorResult
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (takes amount)
open PortDeadlineMerge (key)
variable {D M S U : Nat}

structure Data (x:Ctrl F P) (M S U D:Nat)
    (s:Frontline F P) (w:Books P) (routes:Nat→List Nat) (N j:Nat) : Prop where
  mask : ∀i,i<N→x.index (M+i)=(w.sets j i).toNat
  ink : ∀i,i<N→w.sets j i=true→x.index (S+i)=(decide (i∈routes j)).toNat
  height : ∀i∈s.desk.shelf.axes,PortDeadlineMerge.key x (U+2*i)=H w i
  cost : ∀i∈s.desk.shelf.axes,PortDeadlineMerge.key x (D+2*i)=w.p i

include c

theorem Sites.measured (d:Child w j k) (lim:2*grand u≤N)
    (mask:Mask x B N u w k (L₀)) (v:Data x M S U D s (W) routes N j) :
    PortDoorExec.amount x B D M (2*grand u)=price (W).p (Slice.reals u w j (sub)) := by
  have str (i) (li:i<N):x.index (M+i)=(w.sets j i).toNat:=v.mask i li
  have listEq :
      ((List.range (2*grand u)).filter fun i=>decide (x.index (B+i)≠0) && decide (x.index (M+i)≠0))
       =Slice.reals u w j (sub) := by
    rw [c.rawList d lim mask]
    apply List.filter_congr
    intro i hi
    rw [str _ (Nat.lt_of_lt_of_le (List.mem_range.mp hi) lim)]
    cases w.sets j i <;> simp
  rw [PortDoorExec.amount,listEq]
  unfold price
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i hi
  rw [c.rawList d lim mask] at hi
  have pn:=(List.mem_filter.mp hi)
  have small:=Nat.lt_of_lt_of_le (List.mem_range.mp pn.1) lim
  have live:=((mask _ small).mp (_root_.of_decide_eq_true (Bool.and_eq_true_iff.mp pn.2).1)).1
  exact v.cost i ((slice a.toRoundInvariant c.mem c.pay).axis live)

theorem Sites.found (d:Child w j k) (m:(J)∈(TQ).units)
    (lib:Library u s w routes storage)
    (v:Data x M S U D s (W) routes N j) (hi:i<N)
    (off:w.sets j (Y)=false)
    (rate:PortDeadlineMerge.key x 12=H (W) (w.tip j)+price (W).p (Slice.reals u w j (sub))) :
    takes x M S U (w.tip j) i ↔ i=(pt) := by
  rw [←c.choose (δ:=δ) d m,opens,ite_eq_right (show (W).sets j (Y)≠true from Bool.eq_false_iff.mp off)]
  have left:x.index (M+i)=(w.sets j i).toNat:=v.mask i hi
  by_cases b:w.sets j i=true
  · have ink:=v.ink i hi b
    have ie:x.index (S+i)≠0 ↔ i∈routes j:=by
      rw [ink]
      by_cases hit:i∈routes j <;> simp [hit]
    have active (p:i=w.tip j ∨ i∈routes j) : i∈s.desk.shelf.axes:=by
      rcases p with rfl|e
      · exact (a.mounted.st.escrow.toNetwork.tipData d.key).1
      have vol:=(lib.stored _ d.key i e).1
      exact vol.axis vol.here
    rw [takes,left,ie,b]
    have yes:(true.toNat≠0):=by decide
    exact ⟨fun p=>⟨b,p.2.1,(v.height i (active p.2.1)).symm.trans (p.2.2.trans rate)⟩,
      fun p=>⟨yes,p.2.1,(v.height i (active p.2.1)).trans (p.2.2.trans rate.symm)⟩⟩
  rw [takes,left,Bool.eq_false_iff.mpr b]
  have bo:(W).sets j i=false:=Bool.eq_false_iff.mpr b
  simp [bo]

theorem Sites.atGate (d:Child w j k) (m:(J)∈(TQ).units) (on:w.sets j (Y)=true) :
    (Y)=(pt) := by
  have p:=c.choose (δ:=0) (i:=Y) d m
  rw [opens,ite_eq_left (show (w.tick s.desk s.mark 0).sets j (Y)=true from on)] at p
  exact p.mp rfl

end PortChart.Exit.Doorway

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (Fade offset fetch fetchRun weigh weighRun seek seekRun)
open PortDeadlineMerge
open PortChart (Cmd Runs block straight test fork setI set_ne set_eq)
open ParityMachine ParityRectRun PortChart
variable {D M S U : Nat}

structure Entry (x: Ctrl F P) (B D U N M S Y₁ T₁ L₁ : Nat) : Prop where
  size : x.index 1=N
  head : x.index 27=U
  cover : x.index 28=M
  tip : x.index 30=T₁
  stripe : x.index 31=S
  gate : x.index 33=Y₁
  top : x.index 35=L₁
  raw : x.index 38=D
  bits : x.index 41=B

def direct := (fetch 12 28 33 ;;ₚ block [.lit 10 0]) ;;ₚ
  fork (.le 12 10) (weigh ;;ₚ PortDoorExec.seek) (block [.mov 20 33])

theorem Entry.still {y:Ctrl F P} (h:Entry x B D U N M S g i l) (f:Fade x y 10 20) :
    Entry y B D U N M S g i l :=
  ⟨(f.same _ (by decide)).trans h.size,(f.same _ (by decide)).trans h.head,
    (f.same _ (by decide)).trans h.cover,(f.same _ (by decide)).trans h.tip,
    (f.same _ (by decide)).trans h.stripe,(f.same _ (by decide)).trans h.gate,
    (f.same _ (by decide)).trans h.top,(f.same _ (by decide)).trans h.raw,
    (f.same _ (by decide)).trans h.bits⟩

theorem Data.still {y:Ctrl F P} (v:Data x M S U D s w routes N j)
    (f:Fade x y 10 20) (mm:49≤M) (ss:49≤S) (uu:49≤U) (dd:49≤D) :
    Data y M S U D s w routes N j :=
  ⟨fun i l=>(f.same _ (by omega)).trans (v.mask i l),fun i l z=>(f.same _ (by omega)).trans (v.ink i l z),
    fun i h=>(f.keyEq (by omega)).trans (v.height i h),fun i h=>(f.keyEq (by omega)).trans (v.cost i h)⟩

theorem maskStill {y:Ctrl F P} (v:Mask x B N u w k L)
    (f:Fade x y 10 20) (bb:49≤B) : Mask y B N u w k L := by
  intro i h
  rw [f.same _ (by omega)]
  exact v i h

include c
theorem Sites.runDirect (d:Child w j k) (m:(J)∈(TQ).units)
    (entry:Entry x B D U N M S (Y) (w.tip j) (2*grand u))
    (lim:2*grand u≤N) (bd:∀i∈s.desk.shelf.axes,i<N)
    (ms:Mask x B N u w k (L₀)) (v:Data x M S U D s (W) routes N j)
    (bb:49≤B) (mm:49≤M) (ss:49≤S) (uu:49≤U) (dd:49≤D) :
    ∃y,Runs sc u direct x y (48*N+31) ∧ Fade x y 10 20 ∧ y.index 20=(pt) := by
  have live := (slice a.toRoundInvariant c.mem c.pay).axis
  have member:(Y)∈s.desk.shelf.axes:=live c.lay.gate
  have small:=bd _ member
  have tip:=bd _ (a.mounted.st.escrow.toNetwork.tipData d.key).1
  have target:=bd _ (live (c.lay.portKey m).1)
  obtain ⟨b,r,e,h⟩:=fetchRun sc u x 12 28 33 (by decide) (by decide) (by decide)
    (by rw [entry.cover];exact mm) (by decide)
  rw [entry.gate] at r
  rw [entry.cover,entry.gate,v.mask _ small] at h
  change b.index 12=(w.sets j (Y)).toNat at h
  let z:=setI b 10 0
  have frame:Fade x z 10 20:=⟨fun i p=>(set_ne _ _ (by omega)).trans (e.same _ (by omega) (by omega)),
    fun i _=>congrFun e.val i,e.field,e.res⟩
  have run:Runs sc u (fetch 12 28 33 ;;ₚ block [.lit 10 0]) x z ((Y)*4+4+1):=
    r.seq (straight sc u b _)
  have p:=entry.still frame
  by_cases on:w.sets j (Y)=true
  · rw [on] at h
    have no:¬test z (.le 12 10):=by change ¬b.index 12≤0;rw [h];decide
    refine ⟨_,(run.seq (Runs.no no (straight sc u z [.mov 20 33]) (weigh ;;ₚ PortDoorExec.seek))).mono
      (by change _ + (1+2)≤_;omega),?_,?_⟩
    · exact ⟨fun i g=>(set_ne _ _ (by omega)).trans (frame.same _ g),frame.val,frame.field,frame.res⟩
    exact (set_eq _ _ _).trans (p.gate.trans (c.atGate d m on))
  have off:=Bool.eq_false_iff.mpr on
  rw [off] at h
  have yes:test z (.le 12 10):=by change b.index 12≤0;rw [h];decide
  obtain ⟨y,q,fix,rate⟩:=weighRun sc u p.bits p.raw p.cover p.top p.head p.tip bb mm dd uu tip lim
  have eq:=frame.trans (fix.span (by decide) (by decide))
  have vz:=v.still frame mm ss uu dd
  rw [c.measured d lim (maskStill ms frame bb) vz,vz.height _ (a.mounted.st.escrow.toNetwork.tipData d.key).1] at rate
  have q' :=entry.still eq
  have choice (i) (hi:i<N):=c.found d m a.prior.main (v.still eq mm ss uu dd) hi off rate
  obtain ⟨t,l,f,k⟩:=PortDoorExec.seekRun sc u q'.size q'.head q'.cover q'.tip q'.stripe ss mm target choice
  exact ⟨_,(run.seq (Runs.yes yes (q.seq l) (block [.mov 20 33]))).mono (by omega),
    eq.trans (Fade.fromSmall f),k⟩

#print axioms Sites.measured
#print axioms Sites.found
#print axioms Sites.atGate
#print axioms Entry.still
#print axioms Data.still
#print axioms maskStill
#print axioms Sites.runDirect
end PortChart.Exit.Doorway
