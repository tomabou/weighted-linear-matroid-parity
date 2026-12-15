import WordGaugeDeckForce
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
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

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

open WordRAM.FieldCPU.DonorScan.Deck (Filled)
def readyList:List Ink:=[(27,.reg .old),(29,.zero),(30,.reg .blk),(36,.reg .dig)]
def starting (n:Nat):List Code:=[.compute false .hit .zero]++cmds readyList (n+1)
theorem stagePrim (s:Boot file.env c p M)
    (loc:Site prog b n (starting n)):
    ∃τ,Run codec I prog (atPC σ file n) (.step (atPC τ (save file .hit 0) (n+25)))
      (3+(9+1+13*M+(9+1+13*0+(9+1+13*p+(9+1+13*totalT c+0))))) ∧
      read τ 27=M ∧ read τ 29=0 ∧ read τ 30=p ∧ read τ 36=totalT c ∧
      (∀i,Small b i→(i<24∨36<i)→ read τ i=read σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have first:=compute (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.hit)
    (loc.cap.down (show n≤_ by omega)) (loc.line 0 (by simp [starting])) Eval.zero fits_zero
  let file':=save file .hit 0
  have v:atReg file'.env .old M:=s.base
  have w:atReg file'.env .blk p:=s.start
  have z:atReg file'.env .dig (totalT c):=s.size
  have pr:=perform (C:=codec) (I:=I) (σ:=σ) (H:=file') (by simp [readyList])
    (show Site prog b (n+1) (cmds readyList (n+1)) from loc.right)
    (.cons (var_read v) v.small (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero
     (.cons (var_read w) w.small (.cons (var_read z) z.small .nil)))) s.neg rfl
  have sp(k:Nat)(le:k≤36):Small b k:=s.space.down (by omega)
  refine ⟨_,.more first pr,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp only [putIx,write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:27≤36)) (by decide),
      write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:27≤36)) (by decide),
      write_other _ _ (sp _ (by decide:29≤36)) (sp _ (by decide:27≤36)) (by decide),write_read _ _ v.small]
  · exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
      ((write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
        (write_read _ _ small_zero))
  · exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:30≤36)) (by decide)).trans
      (write_read _ _ w.small)
  · exact write_read _ _ z.small
  intro i si hi
  apply frame si
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl) <;>exact ⟨s.space.down (by dsimp;decide),by dsimp;omega⟩


def installCmd (n:Nat):List Code:=starting n++(program (n+25)++[.compute false .ti (.reg .tj)])
def installFee (N M p t:Nat):=51+13*(M+p+t)+(55+3*(110+13*N))*t
theorem stage (s:Boot file.env c p M) (a:Plan file.env c)
    (live:Found file.main c) (m:mapped file.main c (totalT c))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (loc:Site prog b n (installCmd n)):
    ∃τ Y l,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+64))) l ∧
      Filled τ M p 0 (totalT c) (logical c) (dense c) ∧ Changes σ τ p (4*totalT c) ∧
      Y.main=file.main ∧ Y.aux=file.aux ∧ Boot Y.env c p M ∧ atReg Y.env .ti (totalC c) ∧
      l≤installFee (physical u.n) M p (totalT c):=by
  obtain ⟨g,start,base,zero,ptr,len,keep,data,res⟩:=stagePrim (codec:=codec) (I:=I) (σ:=σ) s loc.left
  have prep:Plan (save file .hit 0).env c:=⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩
  obtain ⟨τ,J,k,run,_,cells,fr,st,fee⟩:=installed (codec:=codec) (I:=I)
    (file:=save file .hit 0) prep live m legal re next loc.right.left
    base zero ptr len s.begin (s.base.small.down s.bounds) s.fit
  have sent:atReg J.env .tj (totalC c):=by
    unfold atReg;rw [←st.2.2 _ (by decide) (by decide)];exact a.cuts
  have jump:=compute (C:=codec) (I:=I) (σ:=τ) (H:=J) (dst:=.ti)
    (loc.cap.down (show n+63≤n+(installCmd n).length by change n+63≤n+64;omega))
    (loc.line 63 (by change 63<64;decide)) (var_read sent) sent.fit
  refine ⟨τ,_,_,start.append (run.append (.one jump)),cells,
    ⟨fun i si hi off=>(fr.other i si (by omega) off).trans (keep i si hi),fr.data.trans data,
      fr.out.trans res⟩,st.1.symm,st.2.1.symm,s.next ?_,ownEnv J .ti sent.fit,by unfold installFee;omega⟩
  intro i ne h _ t _
  simp only [save,bind,ite_eq_right t]
  simpa only [save,bind,ite_eq_right h] using (st.2.2 i ne h).symm

#print axioms stage
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
