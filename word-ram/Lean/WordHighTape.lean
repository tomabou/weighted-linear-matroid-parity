import WordGaugeScalarGift
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open Balanced (Extend goal Exact Arrangement)
open WordRAM.FieldCPU.Gift (Charged)
variable {a q : File b} {L : Nat→Nat→Int} {R d : Nat}

theorem nativeTape (s:Charged c a q L R d B) (same:file.main=q.main)
    (cfg:Config file.env (after c) B (PortBill.physical u.n+1) (grand u) K)
    (inside:atReg file.env .inner (grand u+1:Nat))
    (one : Native.fetch code σ=.execute false Balanced.drive)
    (two : Native.fetch code (next σ)=.execute false program) :
    ∃z h j v p, Run C I code ⟨σ,file⟩ (.step ⟨next (next σ),{file with main:=z}⟩) j ∧
      j≤billOf (after c) (grand u) ∧
      Balanced.Protected q.main h (grand u) (PortBill.physical u.n+1) ∧ Protected h z ∧
      Extend h (after c).book (axes (after c)) (PortBill.physical u.n+1) ∧
      Index h (after c).book (axes (after c)) dir (PortBill.physical u.n+1) ∧
      GaugeRelocated.Source z (total (after c)) (grand u) K v p ∧ Exchange sc u c v p := by
  have ok:=(WordRelative.Source.cycle c).2.2.2.2.1
  have arr : Arrangement file.env (after c).book (axes (after c)) (grand u) (PortBill.physical u.n+1) :=
    ⟨⟨cfg.toConst,cfg.start,cfg.countAt,by simpa using inside⟩,cfg.cuts,cfg.top,cfg.endAt.small,
      by omega,cfg.reach.down (by rw [Nat.add_assoc];exact Nat.le_refl _)⟩
  have ix:Index file.main (after c).book (axes (after c)) dir (PortBill.physical u.n+1):=same.symm ▸ s.index
  have pr:InputAt sc (grand u) (after c) file.main dir (PortBill.physical u.n+1) 0:=same.symm ▸ s.prices
  obtain ⟨h,j,u₁,g,idx,_,t,e,m⟩:=Balanced.native (C:=C) (I:=I) ok ix arr pr one
  rw [same] at g
  have src:=fromGift s g
  obtain ⟨z,y,u₂,fr,lo,dy,book⟩:=run ok cfg src t e inside.small
  refine ⟨z,h,j+(charge (after c) (grand u)+1),_,_,u₁.append (.one ?_),?_,g,fr,t,idx,book,compare src lo dy⟩
  · unfold Tick;rw [two];exact .execute u₂
  change j≤Balanced.rate (after c) (grand u) at m
  unfold billOf;omega

#print axioms nativeTape
end WordRAM.Native.Low32.Flat.Main
