import PortSignedCapRoute
import PortSplitPC

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine ParityRectRun
open PortChart hiding key choose
open PortChart.Exit (Books Network)
open ForestLine.Executable (Desk)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortSplitPC (chunk install segment)
open PortTracked (body)
open PortController (step)
set_option maxHeartbeats 5200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P} {w : Books P} {a : Desk F P}
  {mark : Nat→Option Nat} {n R K : Nat} {slot : Nat→Nat}

def capSite := signedRoute ;;ₚ block [.lit 80 0]

def capBranch (machine : Recipe .rect (2*K) (4*K+1)) (seed : Cmd) (left : Program)
    (contact cut : Nat) (right : Program) :=
  install machine seed left capSite (.le 79 80) contact cut right

theorem signedRoutePC (machine : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret contact cut : Nat) (left right gap tail : Program)
    (pc : x.pc=beginAt machine seed left) (h : Pack x w a mark n R slot)
    (net : Network u a mark w) (size : w.cs.length≤n) :
    ∃ y k,Segment (step (body machine seed reject ret
      (capBranch machine seed left contact cut right) gap tail) sc u) x y k ∧
      k≤53*n+24 ∧
      y.pc=(if takeBefore (w.cap a mark) (contactTime x) then cut else contact) ∧
      clockRead y=w.cap a mark ∧ contactTime y=contactTime x ∧
      (∀ k,w.winner a mark=some k→
        y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ j,j≠8→j≠9→y.value j=x.value j) := by
  obtain ⟨y,q,flag,price,time,key,frame,val,_,_⟩ := signedRouteRun (sc:=sc) h net
  let z := setI y 80 0
  let dst := if takeBefore (w.cap a mark) (contactTime x) then cut else contact
  have run : Runs sc u capSite x z (53*w.cs.length+22) :=
    q.seq (straight sc u y [.lit 80 0])
  have a₀ : z.index 79=y.index 79 := set_ne _ _ (by decide)
  have b : z.index 80=0 := by simp [z,setI,put]
  have yes : test z (.le 79 80)→dst=contact := by
    intro yes
    change z.index 79≤z.index 80 at yes
    rw [a₀,b,flag] at yes
    cases e : takeBefore (w.cap a mark) (contactTime x) <;> simp_all [dst]
  have no : ¬test z (.le 79 80)→dst=cut := by
    intro no
    change ¬z.index 79≤z.index 80 at no
    rw [a₀,b,flag] at no
    cases e : takeBefore (w.cap a mark) (contactTime x) <;> simp_all [dst]
  obtain ⟨j,s,f⟩ := segment machine seed reject ret contact cut left right gap tail
    (.le 79 80) run pc dst yes no
  refine ⟨jump z dst,j,s,by omega,rfl,?_,time,?_,?_,val⟩
  · simpa [clockRead,jump,z,setI,put,contactTime,PortChart.PriceBank.read,
      PortChart.PriceBank.regs,Adr.atReg] using price
  · intro k hit
    have g := key k hit
    have L := (h.slots k (w.won hit).1).1
    have L' := h.dest
    change z.index (x.index 85)=slot k ∧ z.index (slot k+2)=k
    rw [show z.index (x.index 85)=y.index (x.index 85) from set_ne _ _ (by omega),
      show z.index (slot k+2)=y.index (slot k+2) from set_ne _ _ (by omega)]
    exact g
  · intro j h
    have p : j≠80 := by have := h.1;omega
    change z.index j=x.index j
    exact (set_ne _ _ p).trans (frame j h)

#print axioms signedRoutePC
end PortSignedCap
