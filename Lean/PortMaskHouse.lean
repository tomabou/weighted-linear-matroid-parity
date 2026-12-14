import PortMaskGather
import PortMaskInit
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Gate pass invariants. The scalar and price memories are never
modified. The same guard protects the slot roster and permanent bases. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}

structure House (N M T U n : Nat) (w : Books P) (X Y : List Nat) (x : Ctrl F P) : Prop where
  lo : 49≤M
  mid : M+N≤U
  bank : U+N≤T
  raw : Raw N T n w x
  map : Target N M T n w x
  rows : ∀i<N,x.index (U+i)=3 ↔ i∈X
  cols : ∀i<N,x.index (U+i)=4 ↔ i∈Y
  nd : (X++Y).Nodup
  small : PeelArray.bound N (X++Y)
  dim : x.index 1=N

theorem House.keep (a : House N M T U n w X Y x)
    (pass : ∀j,U≤j → j<T+2*N → y.index j=x.index j)
    (dim : y.index 1=x.index 1) : House N M T U n w X Y y := by
  have b:=a.bank
  refine ⟨a.lo,a.mid,b,a.raw.keep (fun j h=>pass _ (by omega)),
    a.map.keep (fun j h l=>pass _ (by omega) (by omega)),?_,?_,a.nd,a.small,dim.trans a.dim⟩
  · intro i l;rw [pass _ (by omega) (by omega),a.rows i l]
  intro i l;rw [pass _ (by omega) (by omega),a.cols i l]

structure Head (N M T U n J E E₀ : Nat) (x : Ctrl F P) : Prop where
  size : x.index 26=2*n
  work : x.index 27=M
  link : x.index 34=T+N
  done : x.index 36=E₀
  role : x.index 45=U
  map : x.index 46=T
  cursor : x.index 47=J
  stop : x.index 48=E

theorem Head.keep (a : Head N M T U n J E E₀ x)
    (pass : ∀j,(j=26 ∨ j=27 ∨ j=34 ∨ j=36 ∨ 45≤j ∧ j≤48) → y.index j=x.index j) :
    Head N M T U n J E E₀ y :=
  ⟨(pass _ (by decide)).trans a.size,(pass _ (by decide)).trans a.work,
    (pass _ (by decide)).trans a.link,(pass _ (by decide)).trans a.done,
    (pass _ (by decide)).trans a.role,(pass _ (by decide)).trans a.map,
    (pass _ (by decide)).trans a.cursor,(pass _ (by decide)).trans a.stop⟩

structure Back (N M D : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀j,(j<11 ∨ j=22 ∨ 49≤j) → (j<M ∨ M+N≤j) → (j<D ∨ D+N≤j) → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Closed (N M T U n J E E₀ D k : Nat) (w : Books P) (X Y : List Nat)
    (x y : Ctrl F P) : Prop where
  back : Back N M D x y
  head : Head N M T U n J E E₀ y
  data : ∀j<N,y.index (D+j)=(w.zones n k j).toNat
  rows : y.index 24=(X.filter (w.zones n k)).length
  cols : y.index 25=(Y.filter (w.zones n k)).length

def loc := block [.mov 37 47,.inc 37,.inc 37,.inc 37,.get 37 37]
def preset := block [.lit 28 0,.mov 38 27,.lit 39 0,.mov 16 45,.mov 17 46,.mov 21 37]
def origin := loc ;;ₚ preset
def single := (origin ;;ₚ PortGauge.Deck.copy) ;;ₚ gather

structure Entry (N M T U D : Nat) (g : Nat→Bool) (x : Ctrl F P) : Prop where
  dest : x.index 21=D
  map : x.index 17=T
  role : x.index 16=U
  source : Source M N D g false x

def Same (x y : Ctrl F P) := ∀j,j≠37 → j≠28 → j≠38 → j≠39 → j≠16 → j≠17 → j≠21 →
    y.index j=x.index j

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem locRun (sc : Scalars P) (u : Input F P) (q : x.index 47=J)
    (hi : 49≤J) (dst : x.index (J+3)=D) :
    ∃y,Runs sc u loc x y 5 ∧ At x y ∧ (∀j,j≠37 → y.index j=x.index j) ∧ y.index 37=D := by
  let y:=after sc x [.mov 37 47,.inc 37,.inc 37,.inc 37,.get 37 37]
  have same (j : Nat) (e : j≠37) : y.index j=x.index j := by
    simp only [y,after,act];repeat rw [set_ne _ _ e]
  refine ⟨y,straight sc u x _,⟨fun _ l=>same _ (by omega),rfl,rfl,rfl⟩,same,?_⟩
  simp [y,after,act,setI,put,q,dst,show J+3≠37 by omega]

theorem originRun (sc : Scalars P) (u : Input F P) (q : Head N M T U n J E E₀ x)
    (hi : 49≤J) (dst : x.index (J+3)=D) (lo : 49≤M) (mid : M+N≤D)
    (dim : x.index 1=N) (raw : ∀i<N,x.index (D+i)=(g i).toNat) :
    ∃y,Runs sc u origin x y 11 ∧ At x y ∧
      Head N M T U n J E E₀ y ∧ Entry N M T U D g y := by
  obtain ⟨v,r,f,a,b⟩:=locRun sc u q.cursor hi dst
  let y:=after sc v [.lit 28 0,.mov 38 27,.lit 39 0,.mov 16 45,.mov 17 46,.mov 21 37]
  have pass : Same x y := by
    intro j e l h i p s z
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
    exact a j e
  have b₀ : At x y := ⟨fun _ h=>pass _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega),f.field,f.val,f.res⟩
  have run : Runs sc u preset v y 6 := straight sc u v _
  refine ⟨y,r.seq run,b₀,q.keep (fun _ h=>pass _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)),b,
    (a 46 (by decide)).trans q.map,(a 45 (by decide)).trans q.role,
    lo,mid,(b₀.keep _ (by decide)).trans dim,rfl,b,(a 27 (by decide)).trans q.work,
    rfl,fun _ l=>(b₀.keep _ (by omega)).trans (raw _ l)⟩

#print axioms originRun
end Masks
end PortTwin
