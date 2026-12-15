import WordSalary
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)

namespace Gather
open WordBootAuxCPU (atPC)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}

/-- Dense high-to-low tags first, trailing padding ignored. -/
def desc (w n : Nat) (z : Coord) : Option Nat :=
  if z.1*w+z.2<n then some (n-1-(z.1*w+z.2)) else none

def take : Expr := .load .digit (.reg .blk) (.reg .old) (.reg .dig)
def leave : Cmd := .store .gram .zero (.reg .outer) (.reg .terms) (.reg .seen)
def guard : Cmd := .store .gram .zero (.reg .outer) (.reg .terms) .zero
def last : Expr := .add (.add (.reg .dig) (.reg .labels)) (.mul (.reg .scale) (.reg .width))
def bumpBlock : Expr := .test last (.add (.reg .blk) (.reg .labels)) (.reg .blk)
def bumpDigit : Expr := .test last .zero (.add (.reg .dig) (.reg .labels))
def dec : Expr := .add (.reg .terms) (.reg .scale)
def body (p : Nat) : List Code := [
    .branch (.reg .terms) .zero (p+7), .compute false .terms dec,
    .compute true .seen take, .execute false leave, .compute false .blk bumpBlock,
    .compute false .dig bumpDigit, .ordinary (.jump p)]
def code (pc : Nat) : List Code :=
  [.lit .blk 0, .lit .dig 0, .execute false guard] ++ body (pc+3)
def Placed (prog : List Code) (pc : Nat) :=
  ∀i<10,prog.getD (pc+i) (.ordinary .abort)=(code pc).getD i (.ordinary .abort)
theorem placed (bef aft : List Code) :
    Placed (bef++code bef.length++aft) bef.length :=
  fun i h=>WordBootCell.embedded _ _ _ i h

variable {l : Reg} {e : Expr} {cmd : Cmd} {aux : Bool}
theorem putReg (space : Small b p) (inst : prog.getD p (.ordinary .abort) = .compute aux l e)
    (read : Eval (file.bank aux) file.env e v t) (fits : Fits b v) :
    Tick C I prog (atPC σ file p)
      (.step (atPC σ {file with env:=bind file.env l v} (p+1))) (t+2) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (prog.getD (idx b p).val _) _ _
  rw [idx_eq space,inst]
  simpa only [onward,next,go,idx_eq space] using
    (Do.compute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=aux) (dst:=l) read fits)

theorem putZero (space : Small b p) (inst : prog.getD p (.ordinary .abort) = .lit l 0) :
    Tick C I prog (atPC σ file p)
      (.step (atPC σ {file with env:=bind file.env l 0} (p+1))) 1 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (prog.getD (idx b p).val _) _ _
  rw [idx_eq space,inst]
  simpa only [onward,next,go,idx_eq space] using
    (Do.lit (C:=C) (I:=I) (σ:=go σ p) (H:=file) l (v:=0) fits_zero)

theorem putMem (space : Small b p) (inst : prog.getD p (.ordinary .abort) = .execute false cmd)
    (run : Exec file.main file.env cmd h t) :
    Tick C I prog (atPC σ file p)
      (.step (atPC σ {file with main:=h} (p+1))) (t+1) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (prog.getD (idx b p).val _) _ _
  rw [idx_eq space,inst]
  simpa only [onward,next,go,idx_eq space,File.save,reduceCtorEq,ite_false] using
    (Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=false) run)

theorem branch (space : Small b p)
    (inst : prog.getD p (.ordinary .abort)=.branch (.reg .terms) .zero (p+7))
    (ix : atReg file.env .terms k) :
    Tick C I prog (atPC σ file p)
      (.step (atPC σ file (if k=0 then p+7 else p+1))) 6 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (prog.getD (idx b p).val _) _ _
  rw [idx_eq space,inst]
  let op := Do.branch (C:=C) (I:=I) (σ:=go σ p) (H:=file) (target:=p+7) (var_read ix) zero_read
  simp only [chosen,next,go,idx_eq space] at op
  split
  next hk => rw [ite_eq_left (by omega)] at op; exact op
  next hk => rw [ite_eq_right (by omega)] at op; exact op

structure Setup (ρ : Env b) (a d R w : Nat) : Prop extends Const ρ where
  source : atReg ρ .old a
  target : atReg ρ .outer d
  br : atReg ρ .blocks R
  bw : atReg ρ .width w

theorem hold {i j : Reg} {u : Int} (s : atReg ρ i v) (no : i≠j) :
    atReg (bind ρ j u) i v := by simpa [bind,atReg,no] using s

theorem Setup.more (s : Setup ρ a d R w) (l : Reg)
    (temp : l=.seen ∨ l=.terms ∨ l=.blk ∨ l=.dig) (v : Int) :
    Setup (bind ρ l v) a d R w := by
  rcases temp with rfl|rfl|rfl|rfl <;>
    exact ⟨⟨hold s.one (by decide),hold s.neg (by decide),s.space⟩,
      hold s.source (by decide),hold s.target (by decide),
      hold s.br (by decide),hold s.bw (by decide)⟩

structure Place (ρ : Env b) (a d R w n k i j : Nat) : Prop extends Setup ρ a d R w where
  rem : atReg ρ .terms k
  blk : atReg ρ .blk i
  dig : atReg ρ .dig j
  count : i*w+j+k=n
  col : j<w

theorem limits (q : Place ρ a d R w n (k+1) i j) (size : n≤R*w) : i<R := by
  apply Classical.byContradiction
  intro h
  have m := Nat.mul_le_mul_right w (show R≤i by omega)
  have := q.count
  omega

theorem hit (q : Place ρ a d R w n k i j) :
    Eval h ρ last ((j:Int)+1+ -1*w) 7 := by
  have := q.col
  have sw := q.bw.small
  unfold Small at sw
  exact .add (.add (var_read q.dig) (var_read q.one) (by unfold Fits;omega))
    (.mul (var_read q.neg) (var_read q.bw) (by unfold Fits;omega)) (by unfold Fits;omega)

theorem advance (room : Small b (p+1))
    (op : prog.getD p (.ordinary .abort)=.compute false .blk bumpBlock)
    (nextOp : prog.getD (p+1) (.ordinary .abort)=.compute false .dig bumpDigit)
    (q : Place file.env a d R w n k i j) (hi : i<R) :
    ∃ ρ' i' j', Run C I prog (atPC σ file p) (.step (atPC σ {file with env:=ρ'} (p+2))) 24 ∧
      Place ρ' a d R w (n+1) k i' j' := by
  have bb := q.br.small.down (show i+1≤R by omega)
  have u := hit (h:=file.main) q
  have v := q.col
  have f := q.count
  have step (e : Nat) (se : Small b e) : Place (bind file.env .blk e) a d R w (e*w+j+k) k e j :=
    ⟨q.toSetup.more _ (by simp) _,one_saved q.rem (by decide),one_bound se,one_saved q.dig (by decide),rfl,v⟩
  by_cases eq : j+1=w
  · have a : Eval file.main file.env (.add (.reg .blk) (.reg .labels)) (i+1:Nat) 3 := by
      rw [Int.natCast_add]
      exact .add (var_read q.blk) (var_read q.one) (by simpa using nat_fits bb)
    rw [show (j:Int)+1+ -1*w=0 by omega] at u
    have t := putReg (C:=C) (σ:=σ) (I:=I) (file:=file) (room.down (by omega)) op
      (.yes u a) (nat_fits bb)
    have g := step _ bb
    have y := hit (h:=file.main) g
    rw [show (j:Int)+1+ -1*w=0 by omega] at y
    have tt := putReg (C:=C) (σ:=σ) (I:=I) (file:={file with env:=bind file.env .blk (i+1:Nat)})
      room nextOp (.yes y zero_read) fits_zero
    exact ⟨_,i+1,0,.more t (.one tt),g.toSetup.more _ (by simp) _,
      hold g.rem (by decide),hold g.blk (by decide),one_bound small_zero,
      by rw [Nat.succ_mul];omega,by omega⟩
  have t := putReg (C:=C) (σ:=σ) (I:=I) (file:=file) (room.down (by omega)) op
    (.no u (by omega) (var_read q.blk)) (nat_fits q.blk.small)
  have g := step i q.blk.small
  have y := hit (h:=file.main) g
  have sj := q.bw.small.down (show j+1≤w by omega)
  have z : Eval file.main (bind file.env .blk i) (.add (.reg .dig) (.reg .labels)) (j+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read g.dig) (var_read g.one) (by simpa using nat_fits sj)
  have tt := putReg (C:=C) (σ:=σ) (I:=I) (file:={file with env:=bind file.env .blk i})
    room nextOp (.no y (by omega) z) (nat_fits sj)
  exact ⟨_,i,j+1,.more t (.one tt),g.toSetup.more _ (by simp) _,
    hold g.rem (by decide),hold g.blk (by decide),one_bound sj,by omega,by omega⟩

#print axioms advance
end Gather
end Salary
end WordRAM.Native.Low32

