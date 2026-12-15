import WordCPUWholeProgram
import WordCPUHighArrival
import WordCPUReachDebt
import WordGrowCampus
import WordGaugePulseBlank
import WordClockRestartCost

/-! The fixed image stitches the real event search and sender to augmentation,
physical reindexing and the common next-phase PC. Addresses and runtime are
charged in separate ledgers. -/
namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after Reach contactAt)
open WordOrbit (Invoice)
open WordRelative.Source (Phase)
open PortBill (physical)
open PortController (grand)
open StencilPort (header)
open StencilStartup (directory)
open RollKernel (Recipe)
open FieldCPU.ContactSeed.Invoice (margin budget)
open FieldCPU.Restart (rearm outgoing)
open FieldCPU (env)
open FieldCPU.Gift.Restore (highRows highWidth)
open WordRAM.Native.PhaseProgram (water water_step)
open ParityRectRun (jump)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {k b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {sc : Scalars P} {C : Codec F f}
  {weights : Ix b→Word b} {A W baseHi initRoom stepRoom : Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {g : Design}

def billed (a : Recipe .rect (2*k) (4*k+1)) (g : Design) (u : ParityCode.Input F P) (A : Nat) :=
  High.time a A u.n+budget a g.d u.n+outgoing a.tab u

abbrev entry (a : Recipe .rect (2*k) (4*k+1)) (g : Design) (C : Codec F f) (sc : Scalars P)
    (u : ParityCode.Input F P) (W baseHi initRoom stepRoom : Nat)
    (x : Sheet F P) (s : Machine b f) : Prop :=
  ∃ m n,High.Arrival C (binary a g) a.tab sc u (loopHead a g) (WordRenewRoom.cap u W)
    x s m n baseHi ∧ m≤46*grand u+2 ∧ n≤water u.m (x.debt u) initRoom stepRoom

structure Placement (a : Recipe .rect (2*k) (4*k+1)) (g : Design) (b : Nat)
    (u : ParityCode.Input F P) (A baseHi initRoom stepRoom : Nat) : Prop where
  front : ∃p t, p.length=g.dest ∧ binary a g=rearm a.tab p (loopHead a g)++t
  hook : loopHead a g≤(binary a g).length
  basic : baseHi≤directory a.tab u.n+physical u.n*physical u.n
  addresses : ∀ n,margin a g.d (n+High.space a A u.n) (binary a g).length u.n+FieldCPU.Restart.due a.tab u≤n+stepRoom
  continuation : ∀ {c : Cursor sc u}, Enabled a.tab sc u c.x →
    Small b (water u.m (c.x.debt u) initRoom stepRoom+stepRoom)

def program
    (sites : Placement (sc:=sc) a g b u A baseHi initRoom stepRoom)
    (fit : High.Fitted a C weights (binary a g) sc u (libraryAt a g) (table a g) g.out
      (branch a g) (loopHead a g) (successAt a (loopHead a g)) (risePC a g) (routePC a g)
      W (WordRenewRoom.cap u W) (High.premium a u.n A) baseHi (High.reserveAt a u)
      (High.serviceAt a u) (High.bankAt a u))
    (mount : Mounted a g b (binary a g))
    (kpos : 0<k) (weightsFit : W≤(u.n+2)^g.d)
    (wide : Small b (2*WordRAM.Native.Low32.Flat.Main.offset g.d u.n)) :
    WholeProgram a.tab C (env C u weights) (binary a g) sc u (billed a g u A) := by
  refine ⟨entry a g C sc u W baseHi initRoom stepRoom,fun _=>0,?_,?_⟩
  · intro c ls en ph busy s state
    obtain ⟨m,n,input,mem,w⟩:=state
    obtain ⟨head,tail,frontLen,layout⟩:=sites.front
    have dPC : g.dest≤(binary a g).length := by rw [layout,←frontLen];exact FieldCPU.Restart.startIn a.tab head (loopHead a g) tail
    have hpc : (binary a g).length≤margin a g.d (n+High.space a A u.n) (binary a g).length u.n := by
      unfold margin;omega
    have cap := (sites.continuation en).down
      ((sites.addresses n).trans (Nat.add_le_add_right w _))
    have firstRoom := cap.down (Nat.le_add_right _ _)
    obtain ⟨ext,img⟩:=mount.clock
    have fit' := fit
    have input' := input
    rw [img] at fit' input' dPC firstRoom
    obtain ⟨y,Y,S,p,run,fee,live,deck,agree,fresh,hist,relay,blank,st⟩:=
      High.Fitted.passBlank a g.d g.ex g.resume g.halt g.alt (routePC a g) g.dest (risePC a g)
        g.seedPc g.init g.middle g.through ext A baseHi W n kpos en ph busy weightsFit wide
        fit' input' mem firstRoom dPC
    rw [←img] at run st
    have last : Enabled a.tab sc u (contactAt c).x := ⟨en.big,en.even,en.legal,en.good,en.reached.each _⟩
    rw [layout,←frontLen] at st
    have caps := cap
    rw [layout] at caps hpc
    have rd : loopHead a g≤margin a g.d (n+High.space a A u.n) (rearm a.tab head (loopHead a g)++tail).length u.n :=
      (sites.hook.trans (show (binary a g).length≤_ by rw [layout];exact hpc))
    obtain ⟨v,q,go,take,arr,large⟩:=FieldCPU.Restart.loopBack (C:=C) a weights head tail (loopHead a g)
      last busy live fresh deck agree hist relay blank st hpc rd caps
    rw [←layout] at go arr
    rw [←frontLen] at run
    have h : water u.m ((after c).debt u) initRoom stepRoom=water u.m (c.x.debt u) initRoom stepRoom+stepRoom :=
      water_step (WordRelative.Source.drop c) en.reached.debtBudget
    have addr : margin a g.d (n+High.space a A u.n) (binary a g).length u.n+FieldCPU.Restart.due a.tab u≤
        water u.m ((after c).debt u) initRoom stepRoom := by
      rw [h]
      exact (sites.addresses n).trans (Nat.add_le_add_right w _)
    refine ⟨v,p+q,run.append go,⟨_,_,High.Arrival.ofBase arr sites.basic,large,addr⟩,?_⟩
    unfold billed
    omega
  intro c ls en ph done s state
  obtain ⟨m,n,input,mem,w⟩:=state
  have cap := (sites.continuation en).down
    (((Nat.le_add_right _ _).trans (sites.addresses n)).trans (Nat.add_le_add_right w _))
  obtain ⟨ext,img⟩:=mount.clock
  have fit' := fit
  rw [img] at fit' input cap
  obtain ⟨o,j,run,reveal,fee,right⟩:=
    High.Fitted.finishAt a g.d g.ex g.resume g.halt g.alt (routePC a g) g.dest (risePC a g)
      g.seedPc g.init g.middle g.through ext A baseHi W n kpos en ph done fit' input mem cap
  rw [←img] at run
  exact ⟨o,j,run,reveal,by unfold billed;omega⟩

#print axioms program
end WordAudit.Clock.Agenda.Send.High.Grid
