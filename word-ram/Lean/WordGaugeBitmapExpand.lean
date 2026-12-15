import WordGaugeBitmapFresh
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Fresh

def extraTest (col:Bool):Expr:=iteE baseE
    (Tint.eq (.add (aliasE (!col)) (.reg .scale)) (.reg .inner)) .zero
def dummy (col:Bool):=either (Logical.dummy col) (extraTest col)

theorem moreAt (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer j) (mj:j<totalC c):
    Reads h ρ (extraTest col) (bit (usedFresh c col l j)):=by
  have key:=Ingest.addrAt (h:=h) p.toConst _ idx (p.cuts.small.down mj) 5 (by decide)
  rw [s.old.key _ mj] at key
  have q:=Eval.load (a:=.gram) (p.literal 15 (by decide)) key zero_read
  rw [s.old.anchors _ mj] at q
  have v:Reads h ρ baseE (baseRow c j):=.raw q (by decide)
  by_cases n:baseRow c j=0
  · rw [n,Int.natCast_zero] at v
    simp only [usedFresh,n,ne_eq,not_true_eq_false,decide_false,Bool.false_and]
    exact v.yes .zero
  rw [usedFresh,decide_eq_true n,Bool.true_and]
  have et:span u+2*totalC c=totalT c:=rfl
  have hi:endpoint c col j<physical u.n:=high legal re (by unfold side;cases col <;>simp <;>omega)
  have m:=p.wide.down (show endpoint c col j≤physical u.n by omega)
  have x:Reads h ρ (aliasE (!col)) (dir (endpoint c col j)):=p.link idx mj s.old legal re (!col)
  have y:=x.added (.reg p.neg) (by unfold Fits dir;unfold Small at m;omega)
  rw [show (dir (endpoint c col j):Int)+ -1=↑(endpoint c col j) by unfold dir;omega] at y
  exact v.no (by omega) (Reads.equal p.toConst y (.reg pos) m pos.small)

theorem checkDummy (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer j) (mj:j<totalC c):
    Reads h ρ (dummy col) (bit (test c col l j)):=by
  apply (Logical.checkDummy p s pos col idx mj).ite
  · intro n;rw [test,n,Bool.true_or];exact .reg p.one
  intro n;rw [test,n,Bool.false_or];exact moreAt legal re p s pos col idx mj

def bitAt (c:Cursor sc u) (col:Bool) (l:Nat):=if l∈both c col then 1 else 0
def tariff (c:Cursor sc u):=40+4100*totalT c
def choose (col:Bool):=either (search realE (Logical.real col)) (search (.reg .tj) (dummy col))
theorem getChoice (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool):
    ∃k,Eval h ρ (choose col) (bitAt c col l) k ∧
      k+13*bitAt c col l≤tariff c ∧ Small b (bitAt c col l):=by
  have et:span u+2*totalC c=totalT c:=rfl
  have lo:load (Logical.real col)+5≤2050:=by cases col <;>decide
  have hi:load (dummy col)+5≤4100:=by cases col <;>decide
  obtain ⟨a,k,act,fl,ar⟩:=scan (f:=left c id col l) p pos
    (p.size.small.down (show span u≤totalT c by omega)) p.real
    (fun a v _ m t=>Logical.checkReal a s v col t m)
  obtain ⟨b₀,n,sub,fh,dr⟩:=scan (f:=test c col l) p pos p.cuts.small (var_read p.cuts)
    (fun a v _ m t=>checkDummy legal re a s v col t m)
  have eq:l∈both c col ↔ a=true ∨ b₀=true:=(classify c col l).trans
    (or_congr ar.symm dr.symm)
  have:=Nat.mul_le_mul_right (span u) lo
  have:=Nat.mul_le_mul_right (totalC c) hi
  unfold tariff bitAt
  by_cases on:a=true
  · rw [ite_eq_left (eq.mpr (.inl on)),Int.natCast_one]
    rw [bit,ite_eq_left on] at act
    exact ⟨_,.no act (by decide) (var_read p.one),by omega,p.space.down (by decide)⟩
  rw [bit,ite_eq_right on] at act
  by_cases d:b₀=true
  · rw [ite_eq_left (eq.mpr (.inr d)),Int.natCast_one]
    rw [bit,ite_eq_left d] at sub
    exact ⟨_,.yes act sub,by omega,p.space.down (by decide)⟩
  rw [ite_eq_right (mt eq.mp (not_or_intro on d)),Int.natCast_zero]
  rw [bit,ite_eq_right d] at sub
  exact ⟨_,.yes act sub,by omega,small_zero⟩

theorem source (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (p:Plan file.env c) (s:Panels file.main c name) (col:Bool):
    WordRAM.FieldCPU.DonorScan.Deck.Bits.Source (save file .hit 0) (choose col)
      (physical u.n) (tariff c) (bitAt c col):=by
  refine ⟨p.neg,?_⟩
  intro i mi
  have a:Plan (bind (save file .hit 0).env .inner i) c:=
    ⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩
  exact getChoice legal re a s (one_bound (p.wide.down (by omega))) col

#print axioms source
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
