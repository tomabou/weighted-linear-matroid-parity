import PortChartGaugePolishFlags

/-! One-time aperture creation. Fill an identity map in the retired startup queue; read all N² entries from the unmodified old chart; install the new base strictly beyond the full old matrix. No extra startup room assumption. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open ParityPriceDigits (count)
open PortBatchArchive (Banks)
variable {d₀ : Bid} {S₀ : Labels}

def point := block [.mov 24 27,.mov 25 27,.mov 21 1]
def openSpace (t : Table) := ((locate t false ;;ₚ point) ;;ₚ sequence 1) ;;ₚ Reroll.cmd t
def openFee (t : Table) (n g : Nat) :=
  (locateFee n g+3+(2+(physical n*6+1)))+Reroll.cost t n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem pointRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y, Runs sc u point x y 3 ∧ Silent x y ∧
      y.index 27=x.index 27 ∧ y.index 24=x.index 27 ∧ y.index 25=x.index 27 ∧
      y.index 21=x.index 1 := by
  let y := after sc x [.mov 24 27,.mov 25 27,.mov 21 1]
  exact ⟨y,straight sc u x [.mov 24 27,.mov 25 27,.mov 21 1],
    ⟨fun i h=>by simp [y,after,act,setI,put,show i≠24 by omega,show i≠25 by omega,
      show i≠21 by omega],rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

structure Spacious (t : Table) (u : Input F P) (d : Bid) (S₀ : Labels)
    (s : Store F) (x y : Ctrl F P) : Prop where
  live : Live t u (FiveStore.initial (eval s)) y
  banks : Banks t u d S₀ y
  base : y.index (header t+1)=x.index 2
  grown : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)
  keep : ∀i,key t u.n≤i → i<y.index (header t+1) →
    i<queueBase t u ∨ queueBase t u+physical u.n≤i → y.index i=x.index i
  field : ∀i,3≤i → i<x.index 2 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem aperture (sc : Scalars P) (live : Live t u s x) (b : Banks t u d₀ S₀ x) :
    ∃ y, Runs sc u (openSpace t) x y (openFee t u.n (count u)) ∧ Spacious t u d₀ S₀ s x y := by
  obtain ⟨v,p,f,ptr,_⟩ := locateRun sc false live.live.dim b.manifest.pairs
  obtain ⟨w,q,g,d,r,c,dim⟩ := pointRun sc u v
  have common := f.join g
  have lo := Deck.floor t u.n
  have base := ceiling t
  have left : key t u.n≤queueBase t u := by unfold queueBase PortChart.flags;rw [archived];omega
  have pos : positions t u=queueBase t u+2*physical u.n := rfl
  have ext : extent t u=positions t u+count u := rfl
  have room := b.room
  have rank : w.index 21=physical u.n := dim.trans ((f.same _ (by decide)).trans live.live.factors.dim)
  have origin : w.index 27=queueBase t u := d.trans ptr
  obtain ⟨z,o,h⟩ := sequenceRun sc u 1 rank origin (by omega)
  have chart := h.patch.live (common.live live) left (by rw [common.same _ (by omega)];omega)
  have row : z.index 24=queueBase t u := (h.patch.low (by omega) (by decide) (by decide)).trans (r.trans ptr)
  have col : z.index 25=queueBase t u := (h.patch.low (by omega) (by decide) (by decide)).trans (c.trans ptr)
  have m : Reroll.Maps z (physical u.n) id id := by
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i a;rw [row,h.written _ a,Nat.mul_one];rfl
    intro i a;rw [col,h.written _ a,Nat.mul_one];rfl
  obtain ⟨y,paid,post⟩ := Reroll.run sc chart m (mat:=eval s)
    (fun i a j b=>by rw [Reroll.chart,Reroll.cell,ite_eq_left ⟨a,b⟩];rfl)
  have ptr₂ : z.index 2=x.index 2 :=
    (h.patch.low (by omega) (by decide) (by decide)).trans (common.same _ (by decide))
  have old : z.index (header t+1)=x.index (header t+1) :=
    (h.patch.high (by omega) (by have := Deck.span t u.n;omega)).trans (common.same _ (by omega))
  have more := post.grown
  rw [old] at more
  have keep (i : Nat) (a : key t u.n≤i) (l : i<y.index (header t+1))
      (e : i<queueBase t u ∨ queueBase t u+physical u.n≤i) : y.index i=x.index i :=
    (post.keep _ a l).trans ((h.patch.high (by omega) e).trans (common.same _ (by omega)))
  refine ⟨y,((p.seq q).seq o).seq paid,post.live,
    bankMove b (fun _ a b e=>keep _ (by omega) (by omega) (by omega)) (by omega),
    post.base.trans ptr₂,more,keep,?_,post.value.trans (h.patch.val.trans common.val),
    post.result.trans (h.patch.result.trans common.res)⟩
  intro i a e
  exact (post.field _ a (by rw [ptr₂];exact e)).trans (congrFun (h.patch.field.trans common.field) i)


omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Spacious.space (a : Spacious t u d₀ S₀ s x y) (b : Live t u s x) :
    key t u.n+physical u.n*physical u.n≤y.index (header t+1) :=
  Nat.le_trans (Nat.add_le_add_right (bounds b).2 _) a.grown

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Spacious.half (a : Spacious t u d₀ S₀ s x y) (b : Live t u s x)
    (hn : 2≤u.n) (hd : 2*j≤physical u.n) :
    Reroll.control t u.n+32*physical u.n+j*physical u.n≤y.index (header t+1) := by
  have big : 128≤physical u.n := by unfold physical;omega
  have low : 64+j≤physical u.n := by omega
  have bill := Nat.mul_le_mul_right (physical u.n) low
  rw [Nat.add_mul] at bill
  have done := a.space b
  rw [Reroll.control];omega

#print axioms Spacious.space
#print axioms Spacious.half
#print axioms aperture
end Polish
end PortGauge
