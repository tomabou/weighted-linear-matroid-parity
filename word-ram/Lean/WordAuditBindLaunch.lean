import WordAuditBindIncoming
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} {shift:Nat}


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}
theorem jump (a:Result α β D N m r name):
    Result α (go β pc) D N m r name:=
  ⟨a.data,a.output,a.same,a.heads,a.live,a.slots,a.absent,a.final.hdr,a.final.slot,
    a.final.count,a.final.tag,a.final.backup,a.final.here,a.final.zero⟩

def enterCost (N:Nat):=tariff N+(3+224*N)

theorem launch (L:Lines b pc (emit (start h) pc) prog)
    (L₂:Lines b (pc+width (start h)) (Deck.code (pc+width (start h))) prog)
    (pos:δ.pc.val=pc) (bound:Capped (index δ) n) (sm:Small b (n+tariff N))
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D) (base:index δ (h+5)+N=D) (num:index δ 1=N)
    (g:Given δ H D N r name) (co:Const H.env):
    ∃α β U q, Run C I prog ⟨δ,H⟩ (.step ⟨β,U⟩) q ∧ q≤enterCost N ∧
      β.pc.val=pc+width (start h)+28 ∧ Prepared δ α h D N ∧
      Given α H D N r name ∧ Result α β D N (Agenda.shift D N) r name ∧ Deck.Still H U:=by
  obtain ⟨α,i,run,cost,beg,p,a⟩:=incoming (C:=C) (I:=I) L pos bound sm wide low dlo base num g co
  obtain ⟨β,U,j,next,bill,deck,st⟩:=Deck.load (C:=C) (I:=I) L₂ a
  have at₀:atPC α H (pc+width (start h))=⟨α,H⟩:=by
    have p₀:idx b (pc+width (start h))=α.pc:=Fin.ext (by rw [←beg];exact idx_eq α.pc.isLt)
    simp [atPC,go,p₀]
  rw [at₀] at next
  exact ⟨α,go β _,U,_,run.append next,Nat.add_le_add cost bill,idx_eq L₂.cap,p,a.toGiven,jump deck,st⟩

#print axioms launch
end WordAudit.Clock.Bind
