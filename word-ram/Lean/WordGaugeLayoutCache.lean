import WordFieldContactCopyRelay
import WordGiftInput
import WordGaugeStamp
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}


open FieldCPU.ContactSeed.CopyMap
structure VaultPass (H G:File b) (N:Nat):Prop where
  cell:∀a i j k,Small b i→Small b j→(a≠.gram ∨ i≠31 ∨ j≠FieldCPU.ContactSeed.CopyMap.slot)→
        (a≠.gram ∨ i≠7 ∨ j≠N+1)→get G.main a i j k=get H.main a i j k
  aux:G.aux=H.aux
  regs:∀r,r=.blocks∨r=.width→G.env r=H.env r

theorem VaultPass.unseen (p:VaultPass H G N) (small:Small b 66)
    {j:Nat} (s:j≤15) (e:j≠7) (i k:Nat):
    get G.main .gram j i k=get H.main .gram j i k:=by
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using
    p.cell .gram j (idx b i).val k (small.down (by omega)) (idx b i).isLt (.inr (.inl (by omega))) (.inr (.inl e))

theorem VaultPass.bank (p:VaultPass H G N) (r:Banks H m R w K 16 M V):
    Banks G m R w K 16 M V:=by
  refine ⟨?_,?_,by rw [p.aux];exact r.table,?_,r.mb,r.vb,r.cap,r.four,r.room⟩
  · unfold atReg;rw [p.regs _ (by simp)];exact r.blocks
  · unfold atReg;rw [p.regs _ (by simp)];exact r.width
  intro i hi
  have z:=p.cell .digit 0 (idx b i).val 0 small_zero (idx b i).isLt (.inl (by decide)) (.inl (by decide))
  simp only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at z
  exact z.trans (r.main _ hi)

theorem FrameIn.cache (r:FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (bank:Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (p:VaultPass H G (physical inp.n)) (small:Small b 66) (len:Small b (physical inp.n)):
    FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
    Banks G m (highRows inp) (highWidth inp) K 16 M V:=by
  have a:=p.bank bank
  have v:=r.bank
  have t:=v.ordered
  have k:=v.mask
  have z {j:Nat} (s:j≤15) (e:j≠7) (i k:Nat):=p.unseen small s e i k
  have lim:=(WordOrbit.Stamp.capacity r.en.legal r.en.reached).2
  refine ⟨⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,?_,?_,⟨?_,?_,r.live.room⟩⟩,a⟩
  · refine ⟨⟨a.blocks,a.width,a.table,a.main,a.vb,a.mb⟩,v.keys,
      (z (j:=13) (by decide) (by decide) _ _).trans v.saved,
      fun _ mi=>(z (j:=13) (by decide) (by decide) _ _).trans (v.ptr _ mi),v.prices,
      ⟨fun _ mi=>(z (j:=14) (by decide) (by decide) _ _).trans (t.left _ mi),
       fun _ mi=>(z (j:=14) (by decide) (by decide) _ _).trans (t.right _ mi),
       fun _ mi=>(z (j:=14) (by decide) (by decide) _ _).trans (t.keys _ mi),
       (z (j:=5) (by decide) (by decide) _ _).trans t.count⟩,
      ⟨fun _ mi=>(z (j:=2) (by decide) (by decide) _ _).trans (k.first _ mi),
       fun _ mi=>(z (j:=2) (by decide) (by decide) _ _).trans (k.last _ mi),?_⟩⟩
    intro l ml i mi
    have e:=(lim l ml).1
    exact (p.cell .gram 7 l _ (small.down (by decide)) (len.down (Nat.le_of_lt e))
      (.inr (.inl (by decide))) (.inr (.inr (by omega)))).trans (k.bits _ ml _ mi)
  · exact fun _ hi=>(z (j:=8) (by decide) (by decide) _ _).trans (r.rows _ hi)
  · intro i si;rw [z (j:=8) (by decide) (by decide)];exact r.live.toTable _ si
  intro i mi;unfold Relay.parent Relay.key;rw [z (j:=8) (by decide) (by decide)];exact r.live.valid _ mi

#print axioms FrameIn.cache
end WordRAM.Native.Consult.Cross
