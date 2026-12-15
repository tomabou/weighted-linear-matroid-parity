import WordBootRankTwo
import WordBootDegenerate
import WordFieldBootTail

/-! A single finite prefix for rank-zero/odd/rank-two exits and the
true numerical phase-2 initialization on positive even rank ≥ 4. -/
namespace WordBootLinked
set_option maxRecDepth 6800
set_option maxHeartbeats 1500000
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordRAM.FieldCPU (state erase)
open WordRAM.FieldCPU.Gauss (bridge linkCore core port portLength RoomFor Result charge)
open WordRelative.Source (Good seed boot)
open TensorBlocks (Table)
open RollCode (pack Tape)

def front : List Code :=
  WordBootWinner.front ++ WordBootPivotLayout.code WordBootWinner.front.length ++
  WordBootRankTwo.code 474 480
theorem length : front.length=480 := by
  simp only [front,List.length_append,WordBootWinner.frontSize,WordBootPivotLayout.length]
  rfl

def prog (T : Table) (ret : Nat) (tail : List Code) :=
  WordRAM.FieldCPU.Gauss.program T front ret tail

-- Suffix after the rank branch; all label addresses are static in it.
def tailCode (T : Table) (ret : Nat) (tail : List Code) :=
  (core T front.length) ++ (.ordinary (.jump (bridge T front.length)))::
    (WordRAM.FieldCPU.place (WordRAM.FieldCPU.Gauss.loaded T) (bridge T front.length) ret ++ tail)

theorem program_eq (T : Table) (ret : Nat) (tail : List Code) :
    prog T ret tail=WordBootRankTwo.prog 480 (tailCode T ret tail) := by
  simp only [prog,WordRAM.FieldCPU.Gauss.program,linkCore,front,tailCode,WordBootRankTwo.prog,
    WordBootWinner.prog,List.append_assoc]

def addr (T : Table) (ret : Nat) (tail : List Code) (u : Input F P) :=
  max (WordBootWinner.budget u+59*u.m*u.n)
    (max (Address.static (erase (prog T ret tail))) (max (bridge T front.length) (max ret u.n)))

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {C : Codec F f} {T : Table}

omit [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem newRoom {ret : Nat} {tail : List Code} {z : Ctrl F P}
    (bnd : Address.Bounded z (WordBootWinner.budget u+59*u.m*u.n)) :
    RoomFor T front tail ret u (ParityRectRun.idx z z.pc 36 3) (addr T ret tail u) := by
  have e : WordBootWinner.budget u+59*u.m*u.n ≤ addr T ret tail u := Nat.le_max_left _ _
  have big : 3≤addr T ret tail u := by
    have a : 400≤WordBootWinner.budget u := Nat.le_max_left _ _
    omega
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Nat.le_trans bnd.1 e
  · intro i
    by_cases h : i=36
    · subst i; exact big
    · simpa [ParityRectRun.idx,ParityMachine.put,h] using Nat.le_trans (bnd.2 i) e
  · unfold addr prog
    omega
  · unfold addr
    omega
  · unfold addr
    omega
  · unfold addr
    omega

theorem linked (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u))
    {w : Nat→Int} {W : Nat} (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (weightsOK : WordBootWeightSpec.weightsOK u sc w)
    (cap : Small b (addr T ret tail u+charge u)) (room : Small b 479)
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    ∃ (z : Ctrl F P) (H : File b) (Y : Tape F) (q : Nat),
      Run C (rom b C u w) (prog T ret tail) (cold C (rom b C u w))
        (.step (state C H (pack z Y ret))) q ∧
      q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+38+charge u ∧
      Result T u z b (addr T ret tail u+charge u) (seed ok).x.line Y ∧
      WordBootPanel.Main u H w := by
  have h : WordBootWinner.budget u+59*u.m*u.n ≤ addr T ret tail u := Nat.le_max_left _ _
  have cap' : Small b (WordBootWinner.budget u+59*u.m*u.n) :=
    cap.down (Nat.le_trans h (Nat.le_add_right _ _))
  let r := tailCode T ret tail
  let I := rom b C u w
  obtain ⟨z,H,fee,run,fee',hx,prices,bound⟩ := WordBootWinner.input (C:=C) (sc:=sc)
    (WordBootRankTwo.code 474 480++r) legal even bounded weightsOK cap' (room.down (by decide)) price
  have hRun : Run C I (prog T ret tail) (cold C I)
      (.step (atPC (lower b C z) H 474)) fee := by
    rw [program_eq]
    exact run
  let x := ParityRectRun.idx z z.pc 36 3
  have sm : Small b u.m := cap.down (by
    have h : u.n≤addr T ret tail u := by unfold addr; omega
    have h' := legal.2.1
    omega)
  have jump := WordBootRankTwo.large (C:=C) (H:=H) 480 r w hx large room sm
  have hJump : Run C I (prog T ret tail) (atPC (lower b C z) H 474)
      (.step (atPC (lower b C x) H front.length)) 2 := by
    rw [program_eq,length]
    exact jump
  have ix (i : Nat) (hi : i≠36) : x.index i=z.index i := by
    simp [x,ParityRectRun.idx,ParityMachine.put,hi]
  have record : PortPivot.record x=PortPivot.record z := by
    simp [PortPivot.record,ix]
  have win : PortPivot.Winner u x (PortPivot.record x) := by
    rw [record]
    refine ⟨hx.win.offer,?_⟩
    intro j a b m
    simpa only [PortPivot.score,PortEvent.gap,PortEvent.pairPrice,x,ParityRectRun.idx] using hx.win.least j a b m
  obtain ⟨Y,j,run2,fee2,panel,_⟩ := WordRAM.FieldCPU.Gauss.winner C H I.weights large even legal
    ok ((ix 0 (by decide)).trans hx.height) ((ix 1 (by decide)).trans hx.width)
    ((ix 2 (by decide)).trans hx.zero) ((ix 4 (by decide)).trans hx.count)
    ((ix 6 (by decide)).trans hx.endPtr) hx.field hx.result hx.written win
    (newRoom (T:=T) (ret:=ret) (tail:=tail) bound) cap
  exact ⟨x,H,Y,fee+(2+j),hRun.append (hJump.append run2),by omega,panel,prices⟩

def rest (T : Table) (ret : Nat) (tail : List Code) : List Code :=
  WordBootWeightInit.code ++ WordBootWeightProgram.code WordBootMain.P1.length ++
  WordBootWinner.reset ++ WordBootPivotLayout.code WordBootWinner.front.length ++
  WordBootRankTwo.code 474 480 ++ tailCode T ret tail

theorem header_eq (T : Table) (ret : Nat) (tail : List Code) :
    prog T ret tail=WordBootStart.prog (rest T ret tail) := by
  rw [program_eq]
  simp only [WordBootRankTwo.prog,WordBootWinner.prog,WordBootWinner.front,WordBootMain.P2,WordBootMain.P1,
    WordBootMain.P0,WordBootStart.prog,rest,List.append_assoc]

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem empty (sc : Scalars P) (ret : Nat) (tail : List Code) (w : Nat→Int)
    (room : Small b (max 12 (WordBootStart.width u))) (e : u.m=0) :
    Run C (rom b C u w) (prog T ret tail) (cold C (rom b C u w)) (.finish (some [])) 5 := by
  rw [header_eq]
  exact WordBootDegenerate.empty sc _ w room e

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem odd (sc : Scalars P) (ret : Nat) (tail : List Code) (w : Nat→Int)
    (room : Small b (max 12 (WordBootStart.width u))) (e : u.m%2=1) :
    Run C (rom b C u w) (prog T ret tail) (cold C (rom b C u w)) (.finish none) (6*(u.m/2)+6) := by
  rw [header_eq]
  exact WordBootDegenerate.odd sc _ w room e

theorem twoExact {z : Ctrl F P} (legal : u.Legal) (rank : u.m=2)
    (hx : WordBootWinner.WinnerAt sc u z) :
    PortPivot.reply u (PortPivot.record z).line=WordRelative.Source.two sc u := by
  obtain ⟨x,p,start,h,fee⟩ := PortPivot.fullNext (PortPivot.branch []) sc legal (by omega)
  obtain ⟨q,bound,finish⟩ := PortPivot.returnTwo [] sc h rank
  have trace := ParityRectRun.chain start finish
  have cash : q+p≤220*u.m*u.n := by
    have h := PortPivot.prefixCost legal.1 legal.2.1 fee
    omega
  have next := FiveMachine.run_iff.mpr ⟨trace,cash⟩
  have w : PortController.Written sc u x (PortController.grand u) := h.start.prices
  have same := WordRAM.Native.Low32.Seed.Gate.Serial.unique hx.written w
    hx.win h.first.optimal
  unfold WordRelative.Source.two
  rw [next,same]

theorem two (ret : Nat) (tail : List Code) (legal : u.Legal) (rank : u.m=2)
    {w : Nat→Int} {W : Nat} (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (weightsOK : WordBootWeightSpec.weightsOK u sc w)
    (cap : Small b (addr T ret tail u+charge u)) (room : Small b 479)
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    ∃ ans q, Run C (rom b C u w) (prog T ret tail) (cold C (rom b C u w)) (.finish ans) q ∧
      u.right (reveal ans) ∧ q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+41 ∧
      reveal ans=WordRelative.Source.two sc u := by
  have addr0 : WordBootWinner.budget u+59*u.m*u.n ≤ addr T ret tail u :=
    Nat.le_max_left _ _
  have addrN : u.n≤addr T ret tail u := by unfold addr; omega
  obtain ⟨z,H,fee,run,fee',hx,_,bnd⟩ := WordBootWinner.input (C:=C) (sc:=sc)
    (WordBootRankTwo.code 474 480++tailCode T ret tail) legal (by omega) bounded weightsOK
    (cap.down (by omega)) (room.down (by decide : 473≤479)) price
  obtain ⟨ans,q,t,answer,cost,same⟩ := WordBootRankTwo.rank2 (C:=C) (H:=H) 480 (tailCode T ret tail) w hx
    rank room (cap.down (by unfold Input.n at addrN; omega)) (cap.down (by omega))
    (cap.down (by have := bnd.2 30; omega))
  rw [program_eq]
  exact ⟨ans,fee+q,run.append t,answer,by omega,same.trans (twoExact legal rank hx)⟩

#print axioms linked
end WordBootLinked
