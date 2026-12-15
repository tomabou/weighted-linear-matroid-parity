import WordGaugeDeckArm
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

def flagsCmd:=Cmd.loop .outer (.reg .tj) (.store .gram (lit 8) (lit 29) (.reg .outer) baseE)
def Tagged (h:Mem b) (c:Cursor sc u) (n:Nat):=
  ∀j<n,get h .gram 8 29 j=baseRow c j

theorem born (hj:j<totalC c):
    baseRow c j≠0 ↔ fromCut c j∈(contactAt c).x.harvest.board.new:=by
  have rst:=(WordRelative.Source.cycle c).1.restart
  have mk:fromCut c j∈(src c).ledger.cs:=back rst hj
  rw [Salary.Roster.fee rst mk]
  unfold baseRow hint src
  split <;>simp_all

theorem boundTag (hj:j<totalC c) (legal:u.Legal) (re:Reach T sc u (contactAt c).x):
    baseRow c j<physical u.n:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have hb:=WordOrbit.Stamp.vacancy legal re (show fromCut c j∈(contactAt c).x.book.cs from back r hj)
  unfold baseRow hint
  split
  · exact hb
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hb

theorem tagKeys (p:Plan file.env c) (f:Found file.main c) (legal:u.Legal)
    (re:Reach T sc u (contactAt c).x) (code:Native.fetch prog σ=.execute false flagsCmd):
    ∃z,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩)
        (5+totalC c*140) ∧ Frame file.main z 8 29 ∧ Tagged z c (totalC c):=by
  have aux:∃z, Exec file.main file.env flagsCmd z (4+totalC c*140) ∧
        Frame file.main z 8 29 ∧ Tagged z c (totalC c):=by
    apply GaugeClass.loop (c:=137) p.cuts (fun j y=>Frame file.main y 8 29 ∧ Tagged y c j)
      ⟨.id,fun _ m=>by omega⟩
    rintro i mi y ⟨fr,o⟩
    have si:=p.cuts.small.down (Nat.le_of_lt mi)
    have a:Const (bind file.env .outer i):=⟨p.one,p.neg,p.space⟩
    have pos:atReg (bind file.env .outer i) .outer i:=one_bound si
    have key:=Ingest.addrAt (h:=y) a _ pos (p.cuts.small.down mi) 5 (by decide)
    rw [fr.gr _ (p.space.down (by decide)) _ (p.cuts.small.down mi) (.inl (by decide)),f.key _ mi] at key
    have base:=Eval.load (a:=.gram) (a.literal 15 (by decide)) key zero_read
    have other (k:Nat):get y .gram 15 k 0=get file.main .gram 15 k 0:=by
      simpa only [get,show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)]
        using fr.gr 15 (p.space.down (by decide)) (idx b k).val (idx b k).isLt (.inl (by decide)) 0
    rw [other,f.anchors _ mi] at base
    refine ⟨_,.store (a.literal 8 (by decide)) (a.literal 29 (by decide)) (var_read pos) base,
      fr.put _ _,?_⟩
    intro j mj
    rw [read_put _ _ _ (p.space.down (by decide)) (p.space.down (by decide))
      (p.cuts.small.down (by omega)) _ _ _ (nat_fits (p.wide.down (Nat.le_of_lt (boundTag mi legal re))))]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with l|rfl
    · rw [ite_eq_right (by simp [Nat.ne_of_lt l])]
      exact o j l
    simp
  obtain ⟨z,op,fr,o⟩:=aux
  refine ⟨z,.one ?_,fr,o⟩
  unfold Tick;rw [code, show 5+totalC c*140 = (4+totalC c*140)+1 by omega]
  exact .execute op

#print axioms tagKeys
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
