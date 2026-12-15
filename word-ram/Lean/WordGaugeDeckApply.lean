import WordGaugeDeckIssue
import WordGaugeDeckMarks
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

structure Seed (ρ:Env b) (N m:Nat):Prop extends Const ρ where
  terms:atReg ρ .terms N
  base:atReg ρ .old m
  low:37≤m
  fit:Small b (m+N)
def warm:List Ink:=[(27,.reg .old),(29,.zero),(30,.reg .old),(36,.reg .terms)]
def primer (n:Nat):List Code:=[.compute false .hit .zero]++cmds warm (n+1)
def before (n:Nat):List Code:=primer n++WordRAM.FieldCPU.DonorScan.Deck.Bits.loader flagsE (n+25)
def beforeFee (N m:Nat):=50+26*m+440*N
theorem beforeSize:(before n).length=39:=rfl

theorem initPrim (s:Seed file.env N M)
    (loc:Site prog b n (primer n)):
    ∃τ,Run codec I prog (atPC σ file n) (.step (atPC τ (save file .hit 0) (n+25)))
      (3+(9+1+13*M+(9+1+13*0+(9+1+13*M+(9+1+13*N+0))))) ∧
      read τ 27=M ∧ read τ 29=0 ∧ read τ 30=M ∧ read τ 36=N ∧
      (∀i,Small b i→(i<24∨36<i)→ read τ i=read σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have first:=compute (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.hit)
    (loc.cap.down (show n≤_ by omega)) (loc.line 0 (by simp [primer])) Eval.zero fits_zero
  let file':=save file .hit 0
  have v:atReg file'.env .old M:=s.base
  have z:atReg file'.env .terms N:=s.terms
  have pr:=perform (C:=codec) (I:=I) (σ:=σ) (H:=file') (by simp [warm])
    (show Site prog b (n+1) (cmds warm (n+1)) from loc.right)
    (.cons (var_read v) v.small (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero
     (.cons (var_read v) v.small (.cons (var_read z) z.small .nil)))) s.neg rfl
  have sp(k:Nat)(le:k≤36):Small b k:=s.space.down (by omega)
  refine ⟨_,.more first pr,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp only [putIx,write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:27≤36)) (by decide),
      write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:27≤36)) (by decide),
      write_other _ _ (sp _ (by decide:29≤36)) (sp _ (by decide:27≤36)) (by decide),write_read _ _ v.small]
  · exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
      ((write_other _ _ (sp _ (by decide:30≤36)) (sp _ (by decide:29≤36)) (by decide)).trans
        (write_read _ _ small_zero))
  · exact (write_other _ _ (sp _ (by decide:36≤36)) (sp _ (by decide:30≤36)) (by decide)).trans
      (write_read _ _ v.small)
  · exact write_read _ _ z.small
  intro i si hi
  apply frame si
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl) <;>exact ⟨s.space.down (by dsimp;decide),by dsimp;omega⟩

theorem applyBits (s:Seed file.env (physical u.n) M)
    (p:Panel file.main c j) (slot:atReg file.env .ti j)
    (loc:Site prog b n (before n)):
    ∃τ Y l, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+39))) l ∧
      read τ 27=M ∧ read τ 29=0 ∧ (∀i<physical u.n,read τ (M+i)=marks c j i) ∧
      (∀i,Small b i→(i<24∨36<i)→(i<M∨M+physical u.n≤i)→ read τ i=read σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ Stable file Y ∧ l≤beforeFee (physical u.n) M:=by
  obtain ⟨g,a,x,z,y,l,keep,data,res⟩:=initPrim (codec:=codec) (I:=I) (σ:=σ) s loc.left
  have cfg:Const (save file .hit 0).env:=⟨s.one,s.neg,s.space⟩
  obtain ⟨τ,Y,q,run,done,cells,fr,st,fee⟩:=
    WordRAM.FieldCPU.DonorScan.Deck.Bits.transfer (H:=save file .hit 0) (C:=codec) (I:=I) loc.right
      (p.setup (file:=save file .hit 0) cfg slot s.terms) x z y l s.low s.fit
  refine ⟨_,_,_,a.append run,done.base,done.zero,?_,?_,fr.data.trans data,fr.out.trans res,
    ⟨st.1,st.2.1,?_⟩,by unfold beforeFee;omega⟩
  · intro i mi
    have e:=cells i mi
    rw [Nat.zero_add] at e
    exact e 0 (by simp)
  · intro i si hi off
    exact (fr.other i si (by omega) off).trans (keep _ si hi)
  intro r a b;simpa [save,bind,b] using st.2.2 r a b
#print axioms applyBits
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
