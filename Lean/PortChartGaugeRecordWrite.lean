import PortChartGaugeRecordAlign

/-! After a successful search, log its chosen donor plus one in the dedicated output bank. The branch is taken from physical orientation, not an external hint. -/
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

structure Stamp (x y : Ctrl F P) (L r : Nat) : Prop where
  keep : ∀i,quiet i → i≠L → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result
  letter : y.index L=r+1

theorem Stamp.earlier (f : Stable x y) (g : Stamp y z L r) : Stamp x z L r :=
  ⟨fun _ e h=>(g.keep _ e h).trans (f.keep _ e),g.field.trans f.field,
    g.value.trans f.value,g.result.trans f.result,g.letter⟩

theorem Stamp.live [Field F] (a : Stamp x y (A+d) r) (g : Gap t u M A x)
    (p : Address t u M A J x) (count : d<physical u.n)
    (b : Live t u s x) : Live t u s y := by
  have h := ceiling t
  have l := g.lo
  have :=g.low
  have hi := g.hi
  have room:=p.room
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun a.field i)
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  exact a.keep _ (by unfold quiet;omega) (by omega)

theorem Stamp.guard (a : Stamp x y (A+d) r) (g : Gap t u M A x) : Guard t u M A x y := by
  have h:=ceiling t
  have p:=g.lo
  have c:=Deck.span t u.n
  have b:=g.hi
  exact ⟨Nat.le_of_eq (a.keep _ (by unfold quiet;omega) (by omega)).symm,
    fun i l k _=>a.keep _ (by unfold quiet;omega) (by omega),
    fun i _ _=>congrFun a.field i,a.value,a.result⟩

theorem Stamp.inputs (a : Stamp x y (A+d) r) (g : Gap t u M A x) (mask : x.index 27=M)
    (inp : Inputs u H rev i j x) : Inputs u H rev i j y := by
  have h:=g.low
  have hi:=g.hi
  have eq (k : Nat) (e : 22≤k ∧ k≤29) : y.index k=x.index k :=
    a.keep _ (by unfold quiet;omega) (by omega)
  refine ⟨⟨?_,?_⟩,(eq _ (by decide)).trans inp.donor,(eq _ (by decide)).trans inp.gate,
    (eq _ (by decide)).trans inp.side,(eq _ (by decide)).trans inp.zero⟩
  · change 27≤y.index 27;rw [eq _ (by decide),mask];omega
  intro k l
  change y.index (y.index 27+k)=_
  rw [eq 27 (by decide),a.keep _ (by unfold quiet;omega) (by omega)]
  exact inp.ready.data _ l

def cost (n : Nat) := 200*physical n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem emitRun (sc : Scalars P) (u : Input F P) (pos : x.index 31=L)
    (hi : 49≤L) (d : Nat) :
    ∃y,Runs sc u (emit d) x y 3 ∧ Stamp x y L (x.index d) := by
  let m:=setI x 32 (x.index d)
  let v:=setI m 32 (m.index 32+1)
  let y:=setI v (v.index 31) (v.index 32)
  have ptr : v.index 31=L:=pos
  have _:=hi
  refine ⟨y,straight sc u x [.mov 32 d,.inc 32,.save 31 32],?_,rfl,rfl,rfl,?_⟩
  · intro i q e
    unfold quiet at q
    unfold y;rw [ptr,set_ne _ _ e]
    unfold v m;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  unfold y;rw [ptr,set_eq]
  unfold v m;rw [set_eq,set_eq]

theorem writeRun (sc : Scalars P) (u : Input F P) (pos : x.index 31=L)
    (hi : 49≤L) (side : x.index 28=rev.toNat) (zero : x.index 29=0) :
    ∃ y,Runs sc u write x y 5 ∧ Stamp x y L (if rev then x.index 22 else x.index 23) := by
  cases rev
  · obtain ⟨y,e,s⟩:=emitRun sc u pos hi 23
    exact ⟨y,(Runs.yes (d:=.le 28 29) (by rw [PortChart.test,side,zero];decide) e _).mono (by decide),s⟩
  obtain ⟨y,e,s⟩:=emitRun sc u pos hi 22
  exact ⟨y,Runs.no (d:=.le 28 29) (by rw [PortChart.test,side,zero];decide) e _,s⟩

theorem annotateRun (sc : Scalars P) (p : Address t u M A J x)
    (g : Gap t u M A x) (a : Saved t u x (J+7*d+7) E)
    (dim : x.index 1=physical u.n) (small : d<physical u.n)
    (inp : Inputs u H rev i j x) :
    ∃ y,Runs sc u (annotate t) x y (cost u.n) ∧
      Stamp x y (A+d) (if rev then i else j) := by
  obtain ⟨v,e,f,l,r,h⟩:=initialRun sc p a dim
  obtain ⟨m,b,mv,ptr⟩:=alignRun sc u l r (d:=d) (by rw [h];omega)
  have f':=f.trans mv
  have low:=g.low
  have high:=g.hi
  obtain ⟨y,c,z⟩:=writeRun sc u ptr (by omega)
    ((f'.keep _ (by unfold quiet;decide)).trans inp.side)
    ((f'.keep _ (by unfold quiet;decide)).trans inp.zero)
  rw [f'.keep _ (by unfold quiet;decide),f'.keep 23 (by unfold quiet;decide),inp.donor,inp.gate] at z
  exact ⟨y,((e.seq b).seq c).mono (by unfold loadFee Deck.steerFee Reroll.seekFee alignFee cost;omega),
    Stamp.earlier f' z⟩

#print axioms annotateRun
#print axioms Stamp.inputs
#print axioms Stamp.live

end LogCmd
end Trim
end PortGauge
