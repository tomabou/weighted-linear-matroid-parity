import PortOwnerTrimCarrier
import PortEpochCleanFree

/-! Save the actual released cut's ordered endpoints in its dormant slot.
The installed live price card supplies both endpoints and the logical key.
No active-value policy is imposed on any other dormant slots. -/
namespace PortOwnerView.Arm.DensePair
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books)
open PortChart.Exit.Station (forgetKey)
open PortChart.Replay (Untouched many manyRun hop hopRun jumped)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortGauge.Trim.Yard.Files.Repair
open PortGauge.Reroll (control seekFee)
open PortEpoch.Physical.Reader.Clean (stripe Available)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
set_option maxRecDepth 7800
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R k : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {d : Desk F P} {ms : Nat→Option Nat} {f past : Nat→Nat}

def take : List Atom :=
  [.get 35 35,.get 24 28,.inc 28,.get 25 28,.inc 28,.get 26 28]

def post : List Atom := [.save 35 24,.inc 35,.save 35 25]

def command (t : Table) :=
  ((((Remove.start t ;;ₚ PortGauge.Reroll.seek t) ;;ₚ many 35 17) ;;ₚ block take) ;;ₚ
    hop 35 26 2) ;;ₚ block post

def fee (n : Nat) := Remove.startFee (physical n)+PortGauge.Reroll.seekFee n+17+6+(5*physical n+2)+3

structure Wrote (x y : Ctrl F P) (G : Nat) (a b : Nat) : Prop where
  first : y.index G=a
  second : y.index (G+1)=b
  keep : ∀ i,i<10 ∨ 48<i → i≠G → i≠G+1 → y.index i=x.index i
  values : y.value=x.value
  fields : y.field=x.field
  result : y.result=x.result

theorem commandRun (sc : Scalars P) (q : TrimCarrier t u R x s rr w d ms f past)
    (mk : k∈w.cs) (small : 2*k+1<physical u.n)
    (point : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k)
    (ready : Available t u R x w) (floor : control t u.n+17≤R) :
    ∃ y,Runs sc u (command t) x y (fee u.n) ∧
      Wrote x y (stripe u.n R+2*k) (w.link k).1 (w.link k).2 ∧
      Available t u R y (forgetKey w k) := by
  let B:=priceAt (vault u.n R) f k
  let V:=stripe u.n R
  let G:=V+2*k
  have hn:=Nat.lt_of_lt_of_le q.plan.space.legal.1 q.plan.space.legal.2
  have space:=PortGauge.Trim.Yard.Files.space hn q.home.short R
  have large:=space.nonzero
  have lower:=space.upper
  have data:=q.home.data k mk
  have interval:=q.home.interval mk
  have high : 49≤B := by unfold B;omega
  have hv : 49≤V := by unfold V stripe;omega
  obtain ⟨a,ra,fa,cur⟩:=Remove.startRun sc q.plan.space q.plan.arena q.plan.size q.reg large point
  obtain ⟨b,rb,fb,seek,keep⟩:=PortGauge.Reroll.seekRun sc t u ((fa.same _ (by decide)).trans q.plan.size)
  let c:=setI b 35 (b.index 35+17)
  have rc : Runs sc u (many 35 17) b c 17 := manyRun sc u b 35 17
  have latch : c.index 35=control t u.n+17:=by unfold c;rw [set_eq,seek]
  have src : c.index 28=B:=by unfold c;rw [set_ne _ _ (by decide),keep _ (by decide) (by decide)];exact cur.target
  have same (j : Nat) (hj : j<10 ∨ 48<j) : c.index j=x.index j :=
    (set_ne _ _ (by omega)).trans ((fb.same _ (by omega)).trans (fa.same _ (by omega)))
  have pointer : c.index (c.index 35)=V := by
    rw [latch,same _ (by rw [PortGauge.Reroll.controlEq];omega)]
    exact ready.pointer
  have word (j : Nat) : c.index (B+j)=x.index (B+j) := same _ (by omega)
  have f₀ : c.index B=(w.link k).1:=(word 0).trans data.first
  have f₁ : c.index (B+1)=(w.link k).2:=(word 1).trans data.second
  have nm : c.index (B+2)=k:=(word 2).trans data.name
  let p:=after sc c take
  have rp : Runs sc u (block take) c p 6 := straight sc u c _
  have no (n : Nat) (h : n<49) : B≠n := by omega
  have left : p.index 24=(w.link k).1 := by simp (disch := omega) [p,take,after,act,setI,put,pointer,src,f₀,no 22 (by decide),no 23 (by decide),no 26 (by decide),no 27 (by decide),no 33 (by decide),no 34 (by decide),no 35 (by decide)]
  have right : p.index 25=(w.link k).2 := by simp (disch := omega) [p,take,after,act,setI,put,pointer,src,f₁,no 22 (by decide),no 23 (by decide),no 26 (by decide),no 27 (by decide),no 33 (by decide),no 34 (by decide),no 35 (by decide)]
  have key : p.index 26=k := by simp (disch := omega) [p,take,after,act,setI,put,pointer,src,nm,no 22 (by decide),no 23 (by decide),no 26 (by decide),no 27 (by decide),no 33 (by decide),no 34 (by decide),no 35 (by decide)]
  have dest : p.index 35=V := by simp [p,take,after,act,setI,put,pointer]
  have pre (j : Nat) (hj : j<10 ∨ 48<j) : p.index j=c.index j := by
    simp [p,take,after,act,setI,put,show j≠35 by omega,show j≠28 by omega,
      show j≠24 by omega,show j≠25 by omega,show j≠26 by omega]
  let v:=jumped p 35 2 k
  have rv : Runs sc u (hop 35 26 2) p v (k*5+2) := by
    have move:=hopRun sc u p 35 26 2 (by decide) (by decide) (by decide)
    rw [key] at move
    exact move
  have place : v.index 35=G := by
    unfold v jumped G
    rw [set_ne _ _ (by decide),set_eq,dest,Nat.mul_comm]
  have w₀ : v.index 24=(w.link k).1 := by unfold v jumped;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),left]
  have w₁ : v.index 25=(w.link k).2 := by unfold v jumped;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),right]
  let y:=setI (setI (setI v G (w.link k).1) 35 (G+1)) (G+1) (w.link k).2
  have last : Runs sc u (block post) v y 3 := by
    have eq : after sc v post=y := by
      simp [post,after,act,setI,put,y,place,w₀,w₁,show 35≠G by unfold G;omega,
        show 25≠G by unfold G;omega]
    rw [←eq]
    exact straight sc u v _
  have output : Wrote x y G (w.link k).1 (w.link k).2 := by
    refine ⟨?_,?_,?_,fb.val.trans fa.val,fb.field.trans fa.field,fb.res.trans fa.res⟩
    · unfold y
      rw [set_ne _ _ (by omega),set_ne _ _ (by unfold G;omega),set_eq]
    · exact set_eq _ _ _
    intro j hj j₀ j₁
    unfold y v jumped
    rw [set_ne _ _ j₁,set_ne _ _ (by omega : j≠35),set_ne _ _ j₀,
      set_ne _ _ (by omega : j≠11),set_ne _ _ (by omega : j≠35),pre _ hj,same _ hj]
  refine ⟨y,(((((ra.seq rb).seq rc).seq rp).seq rv).seq last).mono (by unfold fee;omega),
    output,⟨⟨?_,ready.small⟩,?_⟩⟩
  · intro j hj gone
    change (y.index (V+2*j),y.index (V+(2*j+1)))=w.link j
    by_cases eq:j=k
    · subst j
      exact Prod.ext output.first (by simpa only [G,Nat.add_assoc] using output.second)
    have old : j∉w.cs:=fun m=>gone ((List.mem_erase_of_ne eq).2 m)
    have oldPair:=ready.raw j hj old
    change (x.index (V+2*j),x.index (V+(2*j+1)))=w.link j at oldPair
    rw [output.keep _ (by omega) (by unfold G;omega) (by unfold G;omega),
      output.keep _ (by omega) (by unfold G;omega) (by unfold G;omega),oldPair]
  · have cap : control t u.n+17<V := by unfold V stripe;omega
    exact (output.keep _ (by rw [PortGauge.Reroll.controlEq];omega) (by unfold G;omega)
      (by unfold G;omega)).trans ready.pointer

#print axioms commandRun
end PortOwnerView.Arm.DensePair
