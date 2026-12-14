import PortRefreshMotion

/-! A physical branch after both decks of price mutations. The old
scan cursor 87 is dead after the signed deck and is used solely to
save the decision before the temporary registers are overwritten. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs)
set_option maxHeartbeats 5200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x : Ctrl F P}

open PortChart.Exit (Books Network Ports)
open ForestLine.Executable (Desk)
variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {slot : Nat→Nat} {δ : Lex P}
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Roster)
open PortRefresh (Plan Prices Resident ClockFrame)
open PortLaunch.Records (ptr)
variable {t : Table} {y z : Ctrl F P} {r : Roster}
open ParityRectRun
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortSplitPC (install segment)
open PortTracked (body)
open PortController (step)
variable {K : Nat}

theorem Advanced.rearm (h : Advanced t u x y R r w a mark δ slot)
    (pack : Pack x w a mark u.n R slot) (wide : 128≤header t) (dst : Nat) :
    Advanced t u x (jump (setI y 80 0) dst) R r w a mark δ slot := by
  let z := jump (setI y 80 0) dst
  have same (j) (m : j≠80) : z.index j=y.index j := set_ne _ _ m
  have res : Resident t u R y z := fun i v=>same i (by omega)
  refine ⟨h.ready.relocated res h.ready.prices,h.prices,?_,h.date,?_,h.untouched,h.field,h.result⟩
  · intro k win
    have hi := (pack.slots k (w.won win).1).1
    exact ⟨(same _ (by have := pack.dest;omega)).trans (h.pointer _ win).1,
      (same _ (by omega)).trans (h.pointer _ win).2⟩
  · intro j pub m
    exact (same _ (by have := pub.1;omega)).trans (h.fixed j pub m)

def motionSite (t : Table) := motionBy t true ;;ₚ block [.lit 80 0]
def motionBranch (machine : Recipe .rect (2*K) (4*K+1)) (seed : Cmd) (left : Program)
    (contact cut : Nat) (right : Program) :=
  install machine seed left (motionSite machine.tab) (.le 87 80) contact cut right

theorem motionPC (machine : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret contact cut : Nat) (left right gap tail : Program)
    (pc : x.pc=beginAt machine seed left) (h : Plan machine.tab u R x r a)
    (wide : 128≤header machine.tab)
    (pack : Pack x w a mark u.n R slot) (safe : BankSafe x w a u.n R slot)
    (p : Placement machine.tab u x R w slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y k,Segment (step (body machine seed reject ret
      (motionBranch machine seed left contact cut right) gap tail) sc u) x y k ∧
      k≤87*w.cs.length+463*PortBill.physical u.n+116 ∧
      y.pc=(if beforeContact x w a mark then cut else contact) ∧
      y.index 87=(if beforeContact x w a mark then 1 else 0) ∧
      Advanced machine.tab u x y R r w a mark δ slot := by
  obtain ⟨y,c,g,m⟩ := motionByRun (sc:=sc) true h wide pack safe p net ports date
  let z := setI y 80 0
  let dst := if beforeContact x w a mark then cut else contact
  have run : Runs sc u (motionSite machine.tab) x z
      (87*w.cs.length+463*PortBill.physical u.n+114) :=
    c.seq (straight sc u y [.lit 80 0])
  have flag : z.index 87=(if beforeContact x w a mark then 1 else 0) := m rfl
  have zero : z.index 80=0 := by simp [z,setI,put]
  have yes : test z (.le 87 80)→dst=contact := by
    intro yes
    change z.index 87≤z.index 80 at yes
    rw [flag,zero] at yes
    cases e : beforeContact x w a mark <;> simp [e,dst] at yes ⊢
  have no : ¬test z (.le 87 80)→dst=cut := by
    intro no
    change ¬z.index 87≤z.index 80 at no
    rw [flag,zero] at no
    cases e : beforeContact x w a mark <;> simp [e,dst] at no ⊢
  obtain ⟨j,q,b⟩ := segment machine seed reject ret contact cut left right gap tail
    (.le 87 80) run pc dst yes no
  exact ⟨jump z dst,j,q,b,rfl,flag,g.rearm pack wide dst⟩

#print axioms Advanced.rearm
#print axioms motionPC

end PortSignedCap
