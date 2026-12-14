import PortMaskCard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Ordered card strips, preserving the exact mask stride in addition
to the contents demanded at the crossing and cleanup stages. -/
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

def drafts (N n : Nat) (w : Books P) (x : Ctrl F P) : Nat→Nat→List Nat→Prop
  | _,_,[]=>True
  | J,D,k::ks=>Draft N n k J D w x ∧ drafts N n w x (J+7) (D+N) ks

def full (N M : Nat) (x : Ctrl F P) : Nat→Nat→List (Gate Nat)→Prop
  | _,_,[]=>True
  | J,D,p::ps=>Full N M J D p x ∧ full N M x (J+7) (D+N) ps

theorem drafts.keep (v : drafts N n w x J D keys)
    (header : ∀i,J≤i → i<J+7*keys.length → y.index i=x.index i)
    (mask : ∀i,D≤i → i<D+N*keys.length → y.index i=x.index i) :
    drafts N n w y J D keys := by
  induction keys generalizing J D with
  | nil=> trivial
  | cons k ks ih=>
    rw [List.length_cons] at header mask
    rw [Nat.mul_succ] at mask
    exact ⟨⟨(header _ (by omega) (by omega)).trans v.1.key,
      (header _ (by omega) (by omega)).trans v.1.ptr,
      fun _ l=>(mask _ (by omega) (by omega)).trans (v.1.raw _ l),v.1.valid⟩,
      ih v.2 (fun _ h l=>header _ (by omega) (by omega)) (fun _ h l=>mask _ (by omega) (by omega))⟩

theorem drafts.split (v : drafts N n w x J D (keys++L)) : drafts N n w x J D keys ∧
    drafts N n w x (J+7*keys.length) (D+N*keys.length) L := by
  induction keys generalizing J D with
  | nil=> exact ⟨trivial,by simpa using v⟩
  | cons k ks ih=>
    obtain ⟨p,q⟩:=ih v.2
    rw [List.length_cons,Nat.mul_succ N,show D+(N*ks.length+N)=D+N+N*ks.length by omega,
      show J+7*(ks.length+1)=J+7+7*ks.length by omega]
    exact ⟨⟨v.1,p⟩,q⟩

theorem full.keep (v : full N M x J D ps)
    (header : ∀i,J≤i → i<J+7*ps.length → y.index i=x.index i)
    (mask : ∀i,D≤i → i<D+N*ps.length → y.index i=x.index i) :
    full N M y J D ps := by
  induction ps generalizing J D with
  | nil=> trivial
  | cons p ps ih=>
    rw [List.length_cons] at header mask
    rw [Nat.mul_succ] at mask
    exact ⟨v.1.keep (fun _ h l=>header _ h (by omega)) (fun _ h l=>mask _ h (by omega)),
      ih v.2 (fun _ h l=>header _ (by omega) (by omega)) (fun _ h l=>mask _ (by omega) (by omega))⟩

theorem full.append {qs : List (Gate Nat)} (p : full N M x J D ps)
    (r : full N M x (J+7*ps.length) (D+N*ps.length) qs) : full N M x J D (ps++qs) := by
  induction ps generalizing J D with
  | nil=> simpa using r
  | cons g gs ih=>
    rw [List.length_cons,Nat.mul_succ N,show D+(N*gs.length+N)=D+N+N*gs.length by omega,
      show J+7*(gs.length+1)=J+7+7*gs.length by omega] at r
    exact ⟨p.1,ih p.2 r⟩

theorem full.bare (v : full N M x J D ps) (lo : M+N≤J) (endAt : J+7*ps.length≤E)
    (sep : E<D) (room : D+N*ps.length≤A) : Seed.blanks N M A E x J ps := by
  induction ps generalizing J D with
  | nil=> trivial
  | cons p ps ih=>
    rw [List.length_cons] at endAt room
    rw [Nat.mul_succ] at room
    have c:=v.1
    refine ⟨⟨lo,by omega,by omega,c.tip,c.bud,c.mode,?_,?_,?_,c.col,c.row⟩,
      ih v.2 (by omega) (by omega) (by omega) (by omega)⟩
    · rw [c.ptr];exact sep
    · rw [c.ptr];omega
    rw [c.ptr];exact c.source

#print axioms drafts.split
#print axioms full.append
#print axioms full.bare
end Masks
end PortTwin
