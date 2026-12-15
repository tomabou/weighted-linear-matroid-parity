import WordGaugeDeckArm
import WordGaugeDeckOrder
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

theorem nrows (v:Reached (baseBook c) (selector (src c)) (rack (src c).board) g₁ ks):
    g₁.rows.length=rowCount c:=by
  obtain ⟨bf,_,rfl⟩:=v
  have r:=(WordRelative.Source.cycle c).1.restart
  have a:=(tour r.contact.vault (selector (src c)) bf).toLayout
  erw [Shelf.rows, a.realB,a.spareD]
  rfl

def Agrees (X:Ctrl F P) (σ:Ordinary.State b f₀) (M N:Nat):=
  ∀i,i≤36∨M≤i∧i<M+N→ X.index i=read σ i

theorem Served.resolve (a:Served σ c p M j) (boot:Boot ρ c p M)
    (v:Reached (baseBook c) (selector (src c)) (rack (src c).board) g₁ ks)
    (ix:Agrees X σ M (physical u.n)) (tape:OnTape X c p) :
    let q:=query (baseBook c) (fromCut c j)
    let is:=opposite g₁ (baseBook c) (fromCut c j)
    RawReady u q X is ∧ Labels X (compact c) (fun _=>0) (X.index 30) is ∧
      X.index 25=totalT c+j:=by
  intro q is
  have p₀:X.index 27=M:=(ix _ (.inl (by decide))).trans a.bank
  have ub:37≤X.index 27:=by rw [p₀];exact boot.low
  have h (i:Nat)(hi:i≤36):=ix _ (.inl hi)
  have r:=nrows v
  have data:=decks tape v (fromCut c j)
  have e:X.index 30=cursor p g₁ (baseBook c) (fromCut c j):=by
    rw [h _ (by decide),a.start]
    cases r₁:Reopen.Gauge.row (baseBook c) (fromCut c j)<;> simp [cursor,beginAt,boundary,reverseAt,r,r₁]
  have l:=congrArg List.length (order v)
  rw [List.length_map,List.length_append,dimensions] at l
  refine ⟨⟨⟨(h _ (by decide)).trans a.pivot,ub,⟨show 27≤X.index 27 by omega,?_⟩,
    (h _ (by decide)).trans a.rev,(h _ (by decide)).trans a.zero⟩,?_,?_,?_⟩,?_,(h _ (by decide)).trans a.key⟩
  · intro i hi
    change X.index (X.index 27+i)=marks c j i
    rw [p₀,ix _ (.inr (by omega)),a.bits i hi]
  · rw [e]
    have :=boot.begin
    unfold cursor;split <;>omega
  · rw [h _ (by decide),a.stop,e]
    cases r₁:Reopen.Gauge.row (baseBook c) (fromCut c j)<;>
      simp [endAt,cursor,is,opposite,reverseAt,r₁,boundary,finish] <;>omega
  · rw [e];exact data.1
  rw [e];exact data.2

theorem aliasing (v:Reached (baseBook c) (selector (src c)) (rack (src c).board) g₁ ks)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (mi:i∈g₁.axes) :
    i<physical u.n ∧ compact c i<totalT c ∧ fromAxis c (compact c i)=i:=by
  change i∈g₁.rows++g₁.cols at mi
  rw [←order v,List.mem_map] at mi
  obtain ⟨w,mem,rfl⟩:=mi
  have bound:w<totalT c:=by
    rw [←dimensions]
    exact WordOrbit.Packed.bound (WordOrbit.Packed.renew c)
      (WordRelative.Source.cycle c).2.2.2.2.1 mem
  have ident:compact c (fromAxis c w)=w:=Compact.Alias.encode _ _
  rw [ident]
  exact ⟨high legal re bound,bound,rfl⟩
#print axioms Served.resolve
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
