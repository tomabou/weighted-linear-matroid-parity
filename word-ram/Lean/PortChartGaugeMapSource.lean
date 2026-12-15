import PortChartGaugeMapPointers

/-! The routed map compiler starts from high-memory labels, pointer words and the actual retained archive, recovering every low register it consumes. The metadata and protected bank never alias the writes. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open PortSlotBijection (swap)
open StencilPivotQueue (Pairs words)
open Form (Patch Raw)
variable {us : Pairs} {Y Z : Nat}

open PortReplayRun (Spool)
open Deck (key)

structure Supply (t : Table) (u : Input F P) (x : Ctrl F P) (rs cs : List Nat)
    (T X Y V : Nat) : Prop where
  ptr : Pointers x (control t u.n) T X Y V
  lower : control t u.n+13≤T
  gap : T+2*physical u.n≤X
  middle : Y=X+rs.length
  limit : V=Y+cs.length
  upper : V≤x.index (header t+1)
  data : Raw x X (rs++cs)

theorem rawSplit (h : Raw x X (rs++cs)) :
    Raw x X rs ∧ Raw x (X+rs.length) cs := by
  induction rs generalizing X with
  | nil => exact ⟨trivial,by simpa using h⟩
  | cons i xs ih =>
    obtain ⟨r,c⟩ := ih h.2
    exact ⟨⟨h.1,r⟩,by rw [List.length_cons,show X+(xs.length+1)=X+1+xs.length by omega];exact c⟩

theorem hand (h : Same x y) (g : Raw x X ys) (lo : 49≤X) : Raw y X ys := by
  induction ys generalizing X with
  | nil => trivial
  | cons i ys ih => exact ⟨(h.same _ (by omega)).trans g.1,ih g.2 (by omega)⟩

variable [Field F]

theorem orderBound (legal : u.Legal) (t : Table) :
    key t u.n+2≤queueBase t u ∧ positions t u≤control t u.n ∧
    extent t u+64*u.n≤control t u.n := by
  have r := archiveDir t u.n
  change archive t u.n=key t u.n+2 at r
  have m := legal.2.1
  have positive := legal.1
  unfold extent positions queueBase PortChart.flags control
  rw [r]
  unfold ParityPriceDigits.count physical Input.n at *
  omega

theorem spoolBound (g : Spool t u x us) (legal : u.Legal) :
    49≤queueBase t u+3*us.length ∧ queueBase t u+5*us.length≤control t u.n ∧
      us.length≤physical u.n := by
  have a := g.fits
  have b := orderBound legal t
  have c := Deck.floor t u.n
  have d : positions t u=queueBase t u+2*physical u.n := rfl
  omega

def heads (t : Table) := recover t ;;ₚ locate t
def makeMaps (t : Table) := heads t ;;ₚ both

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem headsRun (sc : Scalars P) (legal : u.Legal) (sp : Spool t u x us)
    (size : x.index 1=physical u.n)
    (r : Supply t u x rs cs T X Y V) :
    ∃ y,Runs sc u (heads t) x y (physical u.n*66+24) ∧ Same x y ∧
      Source y true (physical u.n) (queueBase t u+3*us.length) X rs us ∧
      Source y false (physical u.n) (queueBase t u+3*us.length) Y cs us ∧
      y.index 24=T ∧ y.index 25=T+physical u.n := by
  obtain ⟨z,p,f,i,j⟩ := recoverRun sc sp size
  have a := controlFloor t u.n
  obtain ⟨y,q,g,b,c,l,m,e,u₁,u₂⟩ := locateRun sc u (r.ptr.move f a) ((f.same _ (by decide)).trans size)
  have h := f.link g
  have lo := r.lower
  have gap := r.gap
  have mid := r.middle
  have last := r.limit
  have d := ((h.same 1 (by decide)).trans size)
  have start := u₁.trans i
  have stop : y.index 13=queueBase t u+3*us.length+2*us.length := by rw [u₂,j];omega
  obtain ⟨rr,cc⟩ := rawSplit (hand h r.data (by omega))
  rw [←mid] at cc
  have low := (spoolBound sp legal).1
  have words₀ : words (tape y) (queueBase t u+3*us.length) us :=
    StencilPivotQueue.copy sp.words (fun _ lo _=>h.same _ (by omega))
  exact ⟨y,(p.seq q).mono (by omega),h,
    ⟨d,start,stop,l,m.trans mid,low,by omega,rr,words₀⟩,
    ⟨d,start,stop,m,e.trans last,low,by omega,cc,words₀⟩,b,c⟩

theorem makeMapsRun (sc : Scalars P) (legal : u.Legal) (sp : Spool t u x us)
    (size : x.index 1=physical u.n)
    (r : Supply t u x rs cs T X Y V) (small : rs.length+cs.length≤physical u.n) :
    ∃ y,Runs sc u (makeMaps t) x y (61*physical u.n*physical u.n) ∧
      (∃ z,Same x z ∧ Patch z y T (T+2*physical u.n)) ∧
      Maps y (physical u.n) (routed (physical u.n) rs us) (routed (physical u.n) cs us) := by
  obtain ⟨z,p,h,a,b,v,u₁⟩ := headsRun sc legal sp size r
  have k := spoolBound sp legal
  have l := r.lower
  have m := r.middle
  obtain ⟨y,q,f,d⟩ := bothRun sc u a b v u₁ (by omega) r.gap (by omega)
  have hn : 64≤physical u.n := by have := legal.1;have := legal.2.1;unfold physical;omega
  have cap := bothBound small k.2.2 (by omega)
  have wide := Nat.mul_le_mul_left (physical u.n) hn
  rw [Nat.mul_assoc] at cap
  exact ⟨y,(p.seq q).mono (by rw [Nat.mul_assoc];omega),⟨z,h,f⟩,d⟩

#print axioms makeMapsRun
end Reroll
end PortGauge

