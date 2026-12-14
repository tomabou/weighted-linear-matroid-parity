import PortChartGaugeRecordShape

/-! The consumed gate cursor is at the next seven-word boundary. Align the log with the current card using only unary address arithmetic; the work over all cards is quadratic, not cubic. -/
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
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

open PortChart.Exit.Reopen.Gauge (traverse)
open PortChart.Exit.Reopen.Gauge.Heritage (selector)

open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

namespace LogCmd
open Deck (Anchor Saved Gap Guard)
variable {W₀ I₀ K₀ : Nat} {p₁ : Nat} {a₁ : Ctrl F P}

structure Address (t : Table) (u : Input F P) (M A J : Nat) (x : Ctrl F P) : Prop where
  control : x.index (Reroll.control t u.n)=J
  log : x.index (Reroll.control t u.n+17)=A
  room : A+physical u.n≤x.index (header t+1)
  low : M+physical u.n≤Reroll.control t u.n
  high : Reroll.control t u.n+18≤A

theorem Address.move (p : Address t u M A J x) (g : Gap t u M A x)
    (e : Guard t u M A x y) : Address t u M A J y := by
  have a:=p.low
  have b:=p.high
  have c:=g.lo
  exact ⟨(e.keep _ (by omega) (by omega) (by omega)).trans p.control,
    (e.keep _ (by omega) (by omega) (by omega)).trans p.log,
    Nat.le_trans p.room e.alloc,p.low,p.high⟩

theorem Address.extra (p : Address t u M A J x) (g : Gap t u M A x) :
    Gap t u M (A+physical u.n) x := ⟨g.lo,Nat.le_trans g.hi (Nat.le_add_right _ _),p.room⟩

def quiet (i : Nat) := i<11 ∨ (22≤i ∧ i≤29) ∨ 45≤i
structure Stable (x y : Ctrl F P) : Prop where
  keep : ∀i,quiet i → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem Stable.trans (f : Stable x y) (g : Stable y z) : Stable x z :=
  ⟨fun _ e=>(g.keep _ e).trans (f.keep _ e),g.field.trans f.field,
    g.value.trans f.value,g.result.trans f.result⟩

def loadFee (n : Nat) := Deck.steerFee (physical n)+Reroll.seekFee n+26
def alignFee (d : Nat) := 10*d+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem alignRun (sc : Scalars P) (u : Input F P) (a : x.index 30=J)
    (b : x.index 31=A) (stop : x.index 41=J+7*d) :
    ∃ y,Runs sc u align x y (alignFee d) ∧ Stable x y ∧ y.index 31=A+d := by
  induction d generalizing J A x with
  | zero=>
    have p : test x (.le 41 30):=by rw [PortChart.test,a,stop];omega
    exact ⟨x,(Runs.stop sc u p advance).mono (by unfold alignFee;decide),
      ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,b⟩
  | succ d ih=>
    have p : ¬test x (.le 41 30):=by rw [PortChart.test,a,stop];omega
    let m:=setI x 30 (x.index 30+7)
    let v:=setI m 31 (m.index 31+1)
    have q : Runs sc u advance x v 8:=(Replay.manyRun sc u x 30 7).seq (straight sc u m [.inc 31])
    have f : Stable x v := by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro i e
      unfold quiet at e
      unfold v m;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    have e : v.index 41=J+7+7*d:=by change x.index 41=_;rw [stop];omega
    obtain ⟨y,c,g,h⟩:=ih (x:=v) (J:=J+7) (A:=A+1)
      (by unfold v m;rw [set_ne _ _ (by decide),set_eq,a])
      (by unfold v m;rw [set_eq,set_ne _ _ (by decide),b]) e
    exact ⟨y,(Runs.again p q c).mono (by unfold alignFee;omega),f.trans g,by rw [h];omega⟩


open Deck (stepOps steer steerFee)

theorem steerTight (sc : Scalars P) (h : Saved t u x J E) (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (steer t) x y (steerFee (physical u.n)) ∧
      Stable x y ∧ Anchor t u y J E := by
  let start := setI x 40 (header t+8)
  have p : Runs sc u (block [.lit 40 (header t+8)]) x start 1 := straight sc u x _
  have m := hopRun sc u start 40 1 12 (by decide) (by decide) (by decide)
  have eq : start.index 1=physical u.n := dim
  rw [eq] at m
  let v := jumped start 40 12 (physical u.n)
  have anchor : v.index 40=key t u.n := by
    rw [Deck.span]
    simp [v,jumped,start,setI,put]
  have low := Deck.floor t u.n
  have c : v.index (key t u.n)=J := by
    simp [v,jumped,start,setI,put,show key t u.n≠11 by omega,show key t u.n≠40 by omega,h.cursor]
  have endAt : v.index (key t u.n+1)=E := by
    simp [v,jumped,start,setI,put,show key t u.n+1≠11 by omega,show key t u.n+1≠40 by omega,h.stop]
  let y := after sc v stepOps
  have z : Runs sc u (block stepOps) v y 4 := straight sc u v _
  refine ⟨y,((p.seq m).seq z).mono (by unfold steerFee;omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro i hi
    unfold quiet at hi
    simp only [y,stepOps,after,PortChart.act,v,jumped,start]
    repeat rw [set_ne _ _ (by omega)]
  · simp [y,stepOps,after,PortChart.act,setI,put,anchor]
  · simp [y,stepOps,after,PortChart.act,setI,put,anchor,c]
  simp [y,stepOps,after,PortChart.act,setI,put,anchor,
    show key t u.n+1≠40 by omega,show key t u.n+1≠41 by omega,endAt]

theorem initialRun (sc : Scalars P) (p : Address t u M A J x)
    (s : Saved t u x (B+7) E) (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u (initial t) x y (loadFee u.n) ∧ Stable x y ∧
      y.index 30=J+7 ∧ y.index 31=A ∧ y.index 41=B+7 := by
  have lo:=Reroll.controlFloor t u.n
  obtain ⟨v,a,f,g⟩:=steerTight sc s dim
  obtain ⟨m,b,e,ptr,f₀⟩:=Reroll.seekRun sc t u ((f.keep _ (by unfold quiet;decide)).trans dim)
  obtain ⟨q,c,k,ptr',j,f₁⟩:=Reroll.takeWordRun sc u 30 0 (by decide) ptr lo
  obtain ⟨z,d,l,_,h,f₂⟩:=Reroll.takeWordRun sc u 31 17 (by decide) ptr' (by omega)
  refine ⟨_,((((a.seq b).seq c).seq d).seq (Replay.manyRun sc u z 30 7)).mono
    (by unfold loadFee;omega),⟨?_,l.field.trans (k.field.trans (e.field.trans f.field)),
      l.val.trans (k.val.trans (e.val.trans f.value)),l.res.trans (k.res.trans (e.res.trans f.result))⟩,
    ?_,?_,?_⟩
  · intro i hi
    unfold quiet at hi
    rw [set_ne _ _ (by omega),f₂ _ (by omega) (by omega),f₁ _ (by omega) (by omega),
      f₀ _ (by omega) (by omega)]
    exact f.keep _ hi
  · rw [set_eq,f₂ _ (by decide) (by decide),j,e.same _ (by omega),f.keep _ (by unfold quiet;omega)]
    exact congrArg (·+7) p.control
  · rw [set_ne _ _ (by decide),h,f₁ _ (by omega) (by omega),e.same _ (by omega),f.keep _ (by unfold quiet;omega)]
    exact p.log
  rw [set_ne _ _ (by decide),f₂ _ (by decide) (by decide),f₁ _ (by decide) (by decide),
    f₀ _ (by decide) (by decide),g.cursor]

#print axioms alignRun
#print axioms initialRun

end LogCmd
end Trim
end PortGauge
