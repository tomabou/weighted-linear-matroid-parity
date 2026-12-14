import PortEpochSelectTest
import PortSplitPC
/-! A relocatable four-way dispatcher for exact signed state. Physical
jump targets are fixed before the input and field are known. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}

def switch (p : Program) (cmd : Cmd) (d : Check) (yes no : Nat) :=
  p ++ chunk (addr p) cmd d yes no

def Forked (full p : Program) (cmd : Cmd) (d : Check) (yes no : Nat) :=
  ∃ tail,full=switch p cmd d yes no ++ tail

theorem splitAt {yes no : Nat} (l:Forked full p₀ c d₁ yes no)
    (h:Runs sc u c x y lag) (pc:x.pc=addr p₀)
    (target:Nat) (yt:test y d₁→target=yes)
    (nt:¬test y d₁→target=no) :
    ∃i,Segment (step full sc u) x (jump y target) i ∧ i≤lag+2 := by
  obtain ⟨rest,rfl⟩:=l
  let f := program p₀
  have len : f.length=addr p₀ := by unfold f;rw [progEq,List.length_append];rfl
  have eq : program (switch p₀ c d₁ yes no ++ rest)=
      f ++ c.emit (addr p₀) ++ d₁.op yes::Inst.jump no::rest := by
    unfold f
    rw [progEq,progEq p₀]
    simp only [switch,chunk,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨i,lim,e⟩:=h f (d₁.op yes::Inst.jump no::rest)
  rw [len,show jump x (addr p₀)=x from by rw [←pc];rfl] at e
  let g := f ++ c.emit (addr p₀)
  have endAt : g.length=addr p₀+c.size := by
    unfold g;rw [List.length_append,len,Cmd.length]
  classical
  by_cases b : test y d₁
  · have pt := branchT sc u b g (Inst.jump no::rest) yes
    rw [endAt] at pt
    exact ⟨_,by rw [PortController.step,eq,yt b];exact join e (.go pt (.stay _)),by omega⟩
  have pt := branchF sc u b g (Inst.jump no::rest) yes
  have z := jumpTo sc u y (g++[d₁.op yes]) rest no
  rw [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append] at z
  rw [endAt] at pt z
  exact ⟨_,by rw [PortController.step,eq,nt b];exact join e (.go pt (.go z (.stay _))),by omega⟩

def headCode (t : Table) := choose t ;;ₚ block [.lit 10 0,.lit 11 1]
def tailCode (t : Table) := roots t ;;ₚ block [.lit 10 0]
def nextPC (p : Program) (c : Cmd) := addr p + c.size + 2

def middle (t : Table) (p : Program) (quiet : Nat) :=
  switch p (headCode t) (.le 25 10) quiet (nextPC p (headCode t))
def ending (t : Table) (p : Program) (quiet pi : Nat) :=
  let b:=middle t p quiet
  switch b skip (.le 25 11) pi (nextPC b skip)
def track (t : Table) (p : Program) (quiet pi pp cross : Nat) :=
  switch (ending t p quiet pi) (tailCode t) (.le 18 10) cross pp
def Site (t : Table) (full p : Program) (quiet pi pp cross : Nat) :=
  ∃ rest,full=track t p quiet pi pp cross ++ rest

theorem onward (p : Program) (c : Cmd) (d:Check) (l r:Nat) :
    addr (switch p c d l r)=nextPC p c:=by
  unfold switch nextPC addr chunk
  rw [List.length_append,List.length_append,Cmd.length]
  simp only [List.length_cons,List.length_nil]
  omega

theorem Site.first (s : Site t full start quiet pi pp cross) :
    Forked full start (headCode t) (.le 25 10) quiet (addr (middle t start quiet)):=by
  unfold middle
  rw [onward]
  obtain ⟨rest,g⟩:=s
  unfold track ending switch at g
  dsimp only at g
  rw [List.append_assoc,List.append_assoc] at g
  exact ⟨_,g⟩

theorem Site.second (s : Site t full start quiet pi pp cross) :
    Forked full (middle t start quiet) skip (.le 25 11) pi (addr (ending t start quiet pi)):=by
  unfold ending;dsimp only;rw [onward]
  obtain ⟨rest,g⟩:=s
  unfold track ending switch at g
  dsimp only at g
  rw [List.append_assoc] at g
  exact ⟨_,g⟩

theorem Site.third (s : Site t full start quiet pi pp cross) :
    Forked full (ending t start quiet pi) (tailCode t) (.le 18 10) cross pp := s

#print axioms splitAt
end PortEpoch.Later.Selection
