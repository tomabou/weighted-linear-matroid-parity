import PortMaskSpare
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Construct the only two control words missing on input:
a numeric fresh-name offset and the rewind sentinel at the exclusive end. -/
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
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortChart.Replay (many manyRun)

structure Stamp (Z J E n : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀i,(i<10 ∨ i=22 ∨ 49≤i) → i≠Z+14 → i≠E → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  bound : y.index (Z+14)=n
  endAt : y.index E=J

def find (t : Table) := (PortRoster.prep t ;;ₚ block [.lit 16 0,.lit 17 0]) ;;ₚ greatest
def rewind := block [.get 47 35,.inc 35,.get 48 35,.save 48 47]
def store := (rewind ;;ₚ many 35 13) ;;ₚ block [.save 35 17]
def prime (t : Table) := (find t ;;ₚ PortGauge.Reroll.seek t) ;;ₚ store

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem findRun (sc : Scalars P) (p : PortRoster.Layout t u x)
    (a : Support (physical u.n) (extent t u) L x) :
    ∃y,Runs sc u (find t) x y (53*physical u.n+28) ∧ Fixed x y ∧
      y.index 17=Desk.spare L := by
  obtain ⟨v,r,f,h⟩:=PortRoster.prepRun sc p
  let z:=after sc v [.lit 16 0,.lit 17 0]
  have e : Runs sc u (block [.lit 16 0,.lit 17 0]) v z 2 := straight sc u v _
  have fix : Fixed x z := by
    refine ⟨?_,f.field,f.val,f.res⟩
    intro i m;unfold z;rw [after,after,after,act,act,set_ne _ _ (by omega),
      set_ne _ _ (by omega),f.same _ (by omega)]
  have q : Cursor (extent t u) L 0 z := ⟨h.memory,h.cursor,rfl,
    ⟨Nat.le_refl _,fun _ _ e=>False.elim (by omega),.inl rfl⟩⟩
  obtain ⟨y,o,d,b⟩:=greatestRun sc u (a.keep fix) q
  exact ⟨y,((r.seq e).seq o).mono (by unfold physical;omega),fix.trans d,b⟩

theorem rewindRun (sc : Scalars P) (u : Input F P)
    (lo : 49≤Z) (hi : Z+14<E) (addr : x.index 35=Z)
    (first : x.index Z=J) (stop : x.index (Z+1)=E) :
    ∃y,Runs sc u rewind x y 4 ∧
      (∀i,i≠35 → i≠47 → i≠48 → i≠E → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      y.index E=J ∧ y.index 35=Z+1 := by
  let v:=after sc x [.get 47 35,.inc 35,.get 48 35]
  have val : v.index 47=J := by simp [v,after,act,setI,put,addr,first]
  have endAt : v.index 48=E := by
    simp [v,after,act,setI,put,addr,stop,show Z+1≠47 by omega,show Z+1≠35 by omega]
  have pos : v.index 35=Z+1 := by simp [v,after,act,setI,put,addr]
  let y:=setI v (v.index 48) (v.index 47)
  refine ⟨y,straight sc u x [.get 47 35,.inc 35,.get 48 35,.save 48 47],?_,rfl,rfl,rfl,?_,?_⟩
  · intro i a b c d
    unfold y;rw [endAt,set_ne _ _ d]
    simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  · unfold y;rw [endAt,set_eq,val]
  unfold y;rw [endAt,set_ne _ _ (by omega),pos]

theorem storeRun (sc : Scalars P) (u : Input F P)
    (lo : 49≤Z) (hi : Z+14<E) (addr : x.index 35=Z)
    (first : x.index Z=J) (stop : x.index (Z+1)=E) (num : x.index 17=n) :
    ∃ y,Runs sc u store x y 18 ∧ Stamp Z J E n x y := by
  obtain ⟨v,r,g,f,c,o,atE,h⟩:=rewindRun sc u lo hi addr first stop
  let b:=setI v 35 (v.index 35+13)
  have l : b.index 35=Z+14 := by rw [set_eq,h]
  have e : b.index 17=n := (g _ (by decide) (by decide) (by decide) (by omega)).trans num
  let y:=setI b (b.index 35) (b.index 17)
  have p : Runs sc u (block [.save 35 17]) b y 1 := straight sc u b _
  refine ⟨y,(r.seq (manyRun sc u v 35 13)).seq p,⟨?_,f,c,o,?_,?_⟩⟩
  · intro i s m z
    unfold y;rw [l,set_ne _ _ m,show b=setI v 35 (v.index 35+13) from rfl,
      set_ne _ _ (by omega),g _ (by omega) (by omega) (by omega) z]
  · unfold y;rw [l,set_eq,e]
  unfold y;rw [l,set_ne _ _ (by omega),show b=setI v 35 (v.index 35+13) from rfl,
    set_ne _ _ (by omega),atE]

theorem primeRun (sc : Scalars P) (p : PortRoster.Layout t u x)
    (a : Support (physical u.n) (extent t u) L x) (hi : control t u.n+14<E)
    (first : x.index (control t u.n)=J) (stop : x.index (control t u.n+1)=E) :
    ∃y,Runs sc u (prime t) x y (100*physical u.n+49) ∧
      Stamp (control t u.n) J E (Desk.spare L) x y := by
  have bot:=PortGauge.Reroll.controlFloor t u.n
  obtain ⟨v,r,f,vac⟩:=findRun sc p a
  obtain ⟨b,d,g,z,b₁⟩:=PortGauge.Reroll.seekRun sc t u ((f.keep _ (by decide)).trans a.dim)
  have keep (i : Nat) (h : i<10 ∨ i=22 ∨ 49≤i) :=
    (b₁ i (by omega) (by omega)).trans (f.keep i h)
  obtain ⟨y,e,h⟩:=storeRun sc u bot hi z ((keep _ (by omega)).trans first)
    ((keep _ (by omega)).trans stop) ((b₁ _ (by decide) (by decide)).trans vac)
  exact ⟨y,((r.seq d).seq e).mono (by unfold PortGauge.Reroll.seekFee;omega),
    ⟨fun i l j p=>(h.keep i l j p).trans (keep i l),h.field.trans (g.field.trans f.field),
      h.val.trans (g.val.trans f.val),h.res.trans (g.res.trans f.res),h.bound,h.endAt⟩⟩

#print axioms primeRun
end Masks
end PortTwin
