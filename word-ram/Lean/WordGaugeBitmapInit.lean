import WordGaugeBitmapCount
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count

def supply:List Ink:=[(27,posE),(28,countE),(29,.zero),(30,headE),(36,.reg .terms)]
def move:Code:=.ordinary (.mov (.ptr 27) (.reg 28))
def activate (n:Nat):List Code:=cmds supply n++[move]
def activeFee (T:TensorBlocks.Table) (u:Input F P):=280+52*limit T u

theorem moveAt (room:Small b n) (op:prog.getD n (.ordinary .abort)=move)
    (src:read σ 28=i) (dst:read σ 27=p) :
    Native.Tick codec I prog (atPC σ H n) (.step (atPC (WordBootCursor.write σ p i) H (n+1))) 1:=by
  have e:σ.ix (idx b 27)=idx b p:=by
    have small:Small b p:=dst ▸ (σ.ix (idx b 27)).isLt
    exact Fin.ext (dst.trans (idx_eq small).symm)
  apply WordBootAuxCPU.inst room op (R:=.step _)
  unfold Ordinary.dispatch si socket Ordinary.next go WordBootCursor.write
  simp only [idx_eq room,e]
  subst i
  rfl

theorem place (s:Aim file.env T c) (z:file.env .hit=word b 0) (loc:Site prog b n (activate n)):
    ∃τ q,Run codec I prog (atPC σ file n) (.step (atPC τ file (n+31))) q ∧
    read τ 27=register T u ∧ read τ 29=0 ∧ read τ 30=queueBase T u ∧ read τ 36=physical u.n ∧
    read τ (register T u)=nodes u ∧
    (∀i,Small b i→(i<27∨36<i)→i≠register T u→ read τ i=read σ i) ∧
    τ.data=σ.data ∧ τ.out=σ.out ∧ q≤activeFee T u:=by
  have reg:register T u≤limit T u:=by unfold register limit queueBase PortChart.flags PortChart.archive physical;omega
  have ky:=s.cap.down reg
  have len: nodes u≤limit T u:=by unfold limit queueBase;omega
  have cnt:=s.cap.down len
  have ptr:queueBase T u≤limit T u:=Nat.le_add_right _ _
  have top:=s.cap.down ptr
  have body:=perform (C:=codec) (I:=I) (σ:=σ) (H:=file) (by simp [supply])
    (show Site prog b n (cmds supply n) from loc.left)
    (.cons (pos s) ky (.cons (countOf s) cnt (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero
     (.cons (head s) top (.cons (var_read s.dim) s.wide .nil))))) s.neg z
  have sp(k:Nat)(le:k≤36):Small b k:=s.space.down (by omega)
  let y:=putIx σ [(27,register T u),(28,nodes u),(29,0),(30,queueBase T u),(36,physical u.n)]
  have readA:read y 27=register T u:=by
    simp only [y,putIx,write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:27≤36)) (by decide),
    write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:27≤36)) (by decide),
    write_other _ _ (sp _ (by decide:29≤36)) (sp _ (by decide:27≤36)) (by decide),
    write_other _ _ (sp _ (by decide:28≤36)) (sp _ (by decide:27≤36)) (by decide),write_read _ _ ky]
  have readB:read y 28=nodes u:=by
    simp only [y,putIx,write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:28≤36)) (by decide),
    write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:28≤36)) (by decide),
    write_other _ _ (sp _ (by decide:29≤36)) (sp _ (by decide:28≤36)) (by decide),write_read _ _ cnt]
  have store:=moveAt (codec:=codec) (I:=I) (H:=file) (loc.cap.down (show n+30≤n+31 by omega))
     (loc.line 30 (show 30<31 by decide)) readB readA
  have keep (i:Nat) (le:i≤36):read (WordBootCursor.write y (register T u) (nodes u)) i=read y i:=
    write_other _ _ ky (sp _ le) (by have:=s.low;omega)
  refine ⟨_,_,body.append (.one store),(keep _ (by decide)).trans readA,?_,?_,
    (keep _ (by decide)).trans (write_read _ _ s.wide),write_read _ _ cnt,?_,rfl,rfl,?_⟩
  · rw [keep _ (by decide)]
    exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
      ((write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
        (write_read _ _ small_zero))
  · rw [keep _ (by decide)]
    exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:30≤36)) (by decide)).trans
      (write_read _ _ top)
  · intro i si hi ne
    refine (write_other _ _ ky si ne).trans (show read y i=_ from ?_)
    unfold y
    apply frame si
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro t (rfl|rfl|rfl|rfl|rfl) <;>exact ⟨s.space.down (by dsimp;decide),by dsimp;omega⟩
  have hp:physical u.n≤limit T u:=by unfold limit;omega
  unfold activeFee;omega
#print axioms place

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
