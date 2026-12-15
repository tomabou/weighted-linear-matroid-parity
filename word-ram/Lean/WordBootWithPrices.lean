import WordBootLinked

/-! Same-piece startup composition for a fixed price-installation stage
which must run before the stencil overwrites the original numeric panel. -/
namespace WordBootWithPrices
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (state erase)
open WordRAM.FieldCPU.Gauss (suffix ceiling Result charge)
open WordBootAuxCPU (atPC)
open WordRelative.Source (Good boot seed)
open RollCode (Tape pack)
open TensorBlocks (Table)

set_option maxRecDepth 6800
set_option maxHeartbeats 1800000

def frontWith (stage : Nat→List Code) : List Code :=
  WordBootLinked.front++stage WordBootLinked.front.length

def program (T : Table) (stage : Nat→List Code) (ret : Nat) (tail : List Code) :=
  WordRAM.FieldCPU.Gauss.program T (frontWith stage) ret tail

theorem program_eq (T : Table) (stage : Nat→List Code) (ret : Nat) (tail : List Code) :
    program T stage ret tail = WordBootRankTwo.prog 480
      (stage 480++suffix T (frontWith stage).length ret tail) := by
  unfold program
  rw [←WordRAM.FieldCPU.Gauss.tail]
  have l := WordBootLinked.length
  rw [show stage 480=stage WordBootLinked.front.length by rw [l]]
  simp only [frontWith,WordBootLinked.front,WordBootRankTwo.prog,WordBootWinner.prog,List.append_assoc]

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}

/-- Output relation refers to the actual file, not a program input or
an assumed implementation of the numerical sweep. -/
theorem linked {stage : Nat→List Code} (ret : Nat) (tail : List Code)
    (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u))
    {w : Nat→Int} {W B fee : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootWinner.budget u+59*u.m*u.n))
    (room : Small b 479) (price : Small b (2*(2*(u.g*W)+W+1)))
    (cap : Small b (ceiling T (frontWith stage) tail ret (max B u.n)+charge u))
    (ready : File b→Prop)
    (priceStep : ∀ {z H}, WordBootWinner.WinnerAt sc u z → WordBootPanel.Main u H w →
      Address.Bounded z (WordBootWinner.budget u+59*u.m*u.n) →
      ∃ (x : Ctrl F P) (Q : File b) (q : Nat), Run C (rom b C u w) (program T stage ret tail)
        (atPC (lower b C z) H 480) (.step (atPC (lower b C x) Q (frontWith stage).length)) q ∧
      q≤fee ∧ WordBootWinner.WinnerAt sc u x ∧ Address.Bounded x B ∧ ready Q) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (q : Nat),
      Run C (rom b C u w) (program T stage ret tail) (cold C (rom b C u w))
        (.step (state C H (pack x Y ret))) q ∧
      q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+38+fee+charge u ∧ ready H ∧
      Result T u x b (ceiling T (frontWith stage) tail ret (max B u.n)+charge u) (seed ok).x.line Y := by
  let I := rom b C u w
  let r := stage 480++suffix T (frontWith stage).length ret tail
  obtain ⟨z,H,t0,run0,f0,h,main,b0⟩ := WordBootWinner.input (C:=C) (sc:=sc)
    (WordBootRankTwo.code 474 480++r) legal even bounded correct space (room.down (by decide)) price
  let z₁ := ParityRectRun.idx z z.pc 36 3
  have mRoom : Small b u.m := space.down (by
    have c : u.m≤WordBootStart.width u := by unfold WordBootStart.width Address.initial; omega
    unfold WordBootWinner.budget
    omega)
  have run1 := WordBootRankTwo.large (C:=C) (H:=H) 480 r w h large room mRoom
  have r0 : Run C I (program T stage ret tail) (cold C I) (.step (atPC (lower b C z) H 474)) t0 := by
    rw [program_eq]
    exact run0
  have r1 : Run C I (program T stage ret tail) (atPC (lower b C z) H 474)
      (.step (atPC (lower b C z₁) H 480)) 2 := by
    rw [program_eq]
    exact run1
  have ix (i : Nat) (hi : i≠36) : z₁.index i=z.index i := by
    simp [z₁,ParityRectRun.idx,ParityMachine.put,hi]
  have recordEq : PortPivot.record z₁=PortPivot.record z := by simp [PortPivot.record,ix]
  have win : PortPivot.Winner u z₁ (PortPivot.record z₁) := by
    rw [recordEq]
    refine ⟨h.win.offer,?_⟩
    intro j a b m
    simpa only [PortPivot.score,PortEvent.gap,PortEvent.pairPrice,z₁,ParityRectRun.idx] using h.win.least j a b m
  have step : WordBootWinner.WinnerAt sc u z₁ :=
    ⟨h.pc,(ix 0 (by decide)).trans h.height,(ix 1 (by decide)).trans h.width,
      (ix 2 (by decide)).trans h.zero,(ix 4 (by decide)).trans h.count,
      (ix 6 (by decide)).trans h.endPtr,h.field,h.result,h.written,win⟩
  have b1 : Address.Bounded z₁ (WordBootWinner.budget u+59*u.m*u.n) := by
    refine ⟨b0.1,?_⟩
    intro i
    by_cases h : i=36
    · subst i; change 3≤_; unfold WordBootWinner.budget; omega
    · rw [ix i h]; exact b0.2 i
  obtain ⟨x,Q,t2,r2,f2,g,b2,done⟩ := priceStep step main b1
  have b3 : Address.Bounded x (max B u.n) :=
    ⟨Nat.le_trans b2.1 (Nat.le_max_left _ _),fun i => Nat.le_trans (b2.2 i) (Nat.le_max_left _ _)⟩
  have bounds := WordRAM.FieldCPU.Gauss.accommodates (T:=T) (front:=frontWith stage)
    (ret:=ret) (back:=tail) b3 (Nat.le_max_right B u.n)
  obtain ⟨Y,t3,r3,f3,panel,_⟩ := WordRAM.FieldCPU.Gauss.winner C Q I.weights large even legal ok
    g.height g.width g.zero g.count g.endPtr g.field g.result g.written g.win bounds cap
  exact ⟨x,Q,Y,t0+(2+(t2+t3)),r0.append (r1.append (r2.append r3)),by omega,done,panel⟩

#print axioms linked
end WordBootWithPrices
