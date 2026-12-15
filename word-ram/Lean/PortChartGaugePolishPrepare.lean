import PortChartGaugePolishCard

/-! Withdraw the selected endpoint from the copied bit mask. Only the scratch mask and low volatile words change; the persistent cursor is unchanged. -/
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

def index (col : Bool) := if col then 23 else 22
def sealBit (col : Bool) : List Atom := [.lit 28 col.toNat,.lit 29 0,.lit 34 (!col).toNat,.save 33 34]
def disable (col : Bool) := (block [.mov 33 27] ;;ₚ hop 33 (index col) 1) ;;ₚ block (sealBit col)

theorem Masked.selected (h : Masked N M x g) (c : Bool) :
    x.index (index c)=spare g c ∧ spare g c<N := by
  cases c
  · exact ⟨h.row,h.d⟩
  exact ⟨h.column,h.r⟩
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem disableRun (sc : Scalars P) (col : Bool) (h : Masked (physical u.n) M x g)
    (l : key t u.n+2≤M) :
    ∃ y, Runs sc u (disable col) x y (4*physical u.n+7) ∧
      Changes t u M x y ∧ y.index (key t u.n)=x.index (key t u.n) ∧
      Inputs u (filter g col) col g.row g.col y := by
  let v := setI x 33 M
  let z := jumped v 33 1 (spare g col)
  let y := after sc z (sealBit col)
  have p : Runs sc u (block [.mov 33 27]) x v 1 := by
    rw [show v=setI x 33 (x.index 27) by rw [h.mask]]
    exact straight sc u x _
  obtain ⟨reg,hi⟩ := h.selected col
  have q := hopRun sc u v 33 (index col) 1 (by cases col <;> decide)
    (by decide) (by cases col <;> decide)
  have eq : v.index (index col)=spare g col := by
    rw [show v=setI x 33 M from rfl,set_ne _ _ (by cases col <;> decide),reg]
  rw [eq] at q
  have r := straight sc u z (sealBit col)
  have keep (i : Nat) (k : i≠33 ∧ i≠11) : z.index i=x.index i := by
    rw [show z=jumped v 33 1 (spare g col) from rfl,jumped,set_ne _ _ k.2,set_ne _ _ k.1,
      show v=setI x 33 M from rfl,set_ne _ _ k.1]
  have addr : z.index 33=M+spare g col := by simp [z,jumped,v,setI,put]
  have zz (i : Nat) (k : i≠28 ∧ i≠29 ∧ i≠34 ∧ i≠33 ∧ i≠11 ∧ i≠M+spare g col) :
      y.index i=x.index i := by
    simp only [y,sealBit,after,act]
    rw [show (setI (setI (setI z 28 col.toNat) 29 0) 34 (!col).toNat).index 33=M+spare g col from addr]
    repeat rw [set_ne _ _ (by omega)]
    exact keep _ (by omega)
  have lo := h.hi
  have kl := Deck.floor t u.n
  have atRow := (zz 22 (by omega)).trans h.row
  have atCol := (zz 23 (by omega)).trans h.column
  have atMask := (zz 27 (by omega)).trans h.mask
  refine ⟨y,((p.seq q).seq r).mono (by simp only [sealBit,List.length_cons,List.length_nil];omega),
    ⟨fun _ n _ e=>zz _ (by omega),rfl,rfl,rfl⟩,zz _ (by omega),⟨⟨?_,?_⟩,atRow,atCol,?_,?_⟩⟩
  · change 27≤y.index 27;omega
  · intro i m
    change y.index (y.index 27+i)=_
    rw [atMask,mask]
    by_cases same : i=spare g col
    · rw [ite_eq_left same,same]
      simp [y,sealBit,after,act,setI,put,addr]
    rw [ite_eq_right same,zz _ (by omega),h.bits _ m]
  · simp [y,sealBit,after,act,setI,put,addr,show 28≠M+spare g col by omega]
  simp [y,sealBit,after,act,setI,put,addr,show 29≠M+spare g col by omega]

#print axioms disableRun
end Polish
end PortGauge
