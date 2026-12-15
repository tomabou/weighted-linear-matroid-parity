import WordHighSmall
import WordHighTriple
import WordHighChart
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Reentry (Restarted source size)
open Low32.Salary.Gather (desc)
open Low32.Ingest (dir)
abbrev cutTip (W:Books P) (t:Nat) := tip W (Low32.Flat.key W t)
abbrev cutBud (W:Books P) (t:Nat) := bud W (Low32.Flat.key W t)
abbrev sliceRow (W:Books P) (t:Nat) := tipRow W (Low32.Flat.key W t)
def slot (r t:Nat) := r+2*t+1
def parentKey (r:Nat) (W:Books P) (t:Nat) := top r W (cutTip W t) t
def labelKey (start r p:Nat) := if p=0 then 0 else start+(p-r-1)/2
def raw (base:Nat) (i:Nat) := base+i
def billed (d p:Nat) := if p=0 then 0 else d
def axisPrice (W:Books P) (i:Nat) := if W.cs.any (fun j=>W.sets j i) then chargeBook W i else 0
def cutArgs (W:Books P) (base start r t:Nat) :=
  let p:=parentKey r W t
  legs true (labelKey start r p) (billed (raw base (cutBud W t)) p) (raw base (cutTip W t))
def bodyArgs (W:Books P) (base start r i:Nat) :=
  let p:=top r W i W.cs.length
  legs false (labelKey start r p) (billed (raw base i) p) 0

structure Stock (sc:Scalars P) (u:Input F P) (x:Sheet F P) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (m base start t:Nat) : Prop where
  zero:Row sc u V M dec m 0 0 4
  raw:∀i∈axes x,Label sc (Ground u) V M dec m (base+i) (x.book.p i)
  rows:∀j<t,Row sc u V M dec m (start+j) (sliceRow x.book j) 8

variable {base start:Nat}

theorem startStock (a:Restarted c B r w K V M):
    Stock sc u (after c) V M (desc w (grand u)) (size c) (source c) (size c) 0:=by
  have z:Tiny sc u 4 0:=Tiny.zero sc u (by decide)
  have t:Tagged sc (List.range (grand u)) 0 (fun _=>0):=by
    rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),ParityPriceRead.Enc,IntModule.zero_zsmul]
    change ((0:P)+0)+(0+0)=0
    grind
  exact ⟨⟨Reentry.unroll a.zero t (fun _ _=>by decide),z⟩,a.prices,fun _ h=>by omega⟩

def Plan (sc:Scalars P) (u:Input F P) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m K:Nat) (args:Terms Nat) (U:ParityPrice.Lex P) :=
  ∃z v, Rule V M m K 1 args 1 1 z v ∧
    Label sc (Ground u) (putAt V m v) (putAt M m z) dec (m+1) m U

theorem atSlot : labelKey start r (r+2*j+1)=start+j := by
  unfold labelKey;split <;>omega

theorem cutPlan (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u n)
    (s:Stock sc u x V M dec m base start t) (lt:t<x.book.cs.length)
    (fit:3*maxPrice u n≤K) (cover:WordRoll.Covers dec (grand u)) (r:Nat) :
    Plan sc u V M dec m K (cutArgs x.book base start r t) (sliceRow x.book t) := by
  have a:=en.reached.authorized.1
  have mk:=key_mem lt
  have mb:=((rowBound en wgt mk).mono fit)
  have st:=a.state.mounted.st
  obtain ⟨l,h⟩:=st.escrow.axes mk
  have mt:cutTip x.book t∈axes x:=by unfold cutTip tip;split;exact l;exact h
  have md:cutBud x.book t∈axes x:=by unfold cutBud bud;split;exact h;exact l
  have tipP:Row sc u V M dec m (base+cutTip x.book t) (x.book.p (cutTip x.book t)) 4:=
    ⟨(s.raw _ mt).toResident,tinyPrice a mk⟩
  unfold cutArgs parentKey cutTip
  rcases childData a lt r with ⟨e,off⟩|⟨j,ltj,e,sm,eq⟩
  · simp only [e,labelKey,billed,ite_true]
    exact rowRule (a:=true) (s.zero.mono (by decide)) s.zero tipP
      (by unfold sliceRow cutTip;rw [off];unfold orient;grind) mb cover
  have pro:Row sc u V M dec m (base+cutBud x.book t) (x.book.p (cutBud x.book t)) 4:=
    ⟨(s.raw _ md).toResident,sm⟩
  simp only [e,atSlot,billed,ite_eq_right (show r+2*j+1≠0 by omega)]
  exact rowRule (a:=true) (s.rows j ltj) pro tipP
    (by unfold sliceRow cutTip cutBud;rw [eq];unfold orient;grind) mb cover

theorem bodyPlan (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u n)
    (s:Stock sc u x V M dec m base start x.book.cs.length) (mi:i∈axes x)
    (fit:3*maxPrice u n≤K) (cover:WordRoll.Covers dec (grand u)) (r:Nat) :
    Plan sc u V M dec m K (bodyArgs x.book base start r i) (axisPrice x.book i) := by
  have a:=en.reached.authorized.1
  unfold bodyArgs axisPrice
  rcases axisShift (dk a) i r with ⟨e,off⟩|⟨j,hj,e,on,eq⟩
  · have no : ¬x.book.cs.any (fun j=>x.book.sets j i)=true:=by
      intro bad;obtain ⟨j,mj,z⟩:=List.any_eq_true.mp bad
      exact Bool.false_ne_true ((off _ mj).symm.trans z)
    simp only [e,billed,labelKey,ite_true,ite_eq_right no]
    exact rowRule (a:=false) (s.zero.mono (by decide)) s.zero s.zero
      (by unfold orient;grind) ⟨0,(mainAxis sc).zero,by simp⟩ cover
  have mk:=key_mem hj
  have yes:x.book.cs.any (fun j=>x.book.sets j i)=true:=List.any_eq_true.mpr ⟨_,mk,on⟩
  have sm:Row sc u V M dec m (base+i) (x.book.p i) 4:=
    ⟨(s.raw _ mi).toResident,WordRelative.Signed.interiorTag a.state.toRoundInvariant mi ⟨_,mk,on⟩⟩
  simp only [e,atSlot,billed,ite_eq_right (show r+2*j+1≠0 by omega),ite_eq_left yes]
  exact rowRule (a:=false) (s.rows j hj) sm s.zero
    (by rw [eq];unfold orient sliceRow tipRow;grind only)
    ((priceBound en wgt mk on).mono (by omega)) cover

#print axioms cutPlan
#print axioms bodyPlan
end WordRAM.Native.Centers
