import WordSalaryGather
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

structure Row (h : Mem b) (a R w n : Nat) (α : Nat → Int) : Prop where
  cap : n≤R*w
  size : Within n α 16
  word : ∀i<R, ∀j<w, i*w+j<n → get h .digit i a j=α (n-1-(i*w+j))

structure Done (old h : Mem b) (n d k : Nat) (α : Nat→Int) : Prop
    extends Frame old h n d, Write.Stable old h where
  digits : ∀j, k≤j → j<n+1 → get h .gram 0 d j = Reopen.Gauge.Word.pad n α j

theorem Done.store (a : Done old h n d (k+1) α) (sd : Small b d) (sn : Small b (n+1))
    (_lk : k<n+1) (val : Fits b v) (e : v=Reopen.Gauge.Word.pad n α k) :
    Done old (put h .gram 0 d k v) n d k α := by
  have next:=a.toStable.store d k v
  refine ⟨⟨?_,?_,next.main⟩,next,?_⟩
  · intro i si j sj
    rw [read_put _ _ _ small_zero (sd.down (Nat.le_of_lt si)) (sn.down (Nat.le_of_lt sj))
      _ _ _ val,ite_eq_right (by omega)]
    exact a.data _ si _ sj
  · intro i j
    rw [←a.tape i j];simp [get,put,idx_eq (sn.down (by omega : 1≤n+1))]
  intro j sj lt
  rcases Nat.eq_or_lt_of_le sj with rfl|le
  · exact (written small_zero sd (sn.down (Nat.le_of_lt lt)) val).trans e
  rw [read_put _ _ _ small_zero sd (sn.down (Nat.le_of_lt lt)) _ _ _ val,ite_eq_right (by omega)]
  exact a.digits j le lt

theorem iterate (layout : Placed prog pc) (room : Small b (pc+10))
    (size : Small b (n+1))
    (q : Place file.env a d R w n k i j)
    (tab : Row file.aux a R w n α)
    (paid : Done old file.main n d k α) :
    ∃ out, Run C I prog (atPC σ file (pc+3)) (.step (atPC σ out (pc+10))) (6+48*k) ∧
      Done old out.main n d 0 α ∧ out.aux=file.aux ∧ Setup out.env a d R w := by
  induction k generalizing file i j with
  | zero =>
    have yes := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_left rfl] at yes
    exact ⟨_,.one yes,paid,rfl,q.toSetup⟩
  | succ k ih =>
    have no := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_right (Nat.succ_ne_zero k)] at no
    have hi:=limits q tab.cap
    have ne:=q.count
    have sk:=size.down (show k≤n+1 by omega)
    have sub : Eval file.main file.env dec k 3 := by
      have h₀ := Eval.add (h:=file.main) (var_read q.rem) (var_read q.neg)
        (show Fits b ((k+1:Nat)+(-1):Int) by rw [show ((k+1:Nat):Int)+ -1=k by omega];exact nat_fits sk)
      rw [show ((k+1:Nat):Int)+ -1=k by omega] at h₀
      exact h₀
    let g : File b:={file with env:=bind file.env .terms k}
    have sub₁ := putReg (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+4) (aux:=false)
      (l:=.terms) (e:=dec) (room.down (by omega)) (layout 4 (by decide)) sub (nat_fits sk)
    have setup := q.toSetup.more .terms (by simp) k
    have ix : atReg g.env .blk i:=one_saved q.blk (by decide)
    have jx : atReg g.env .dig j:=one_saved q.dig (by decide)
    have load : Eval g.aux g.env take (α k) 4 := by
      have e := tab.word i hi j q.col (by omega)
      rw [show n-1-(i*w+j)=k by omega] at e
      rw [←e]
      exact .load (var_read ix) (var_read setup.source) (var_read jx)
    have fit : Fits b (α k):=q.fits (by have := tab.size k (by omega);omega)
    let y : File b:={g with env:=bind g.env .seen (α k)}
    have sub₂ := putReg (C:=C) (I:=I) (σ:=σ) (file:=g) (p:=pc+5) (aux:=true)
      (l:=.seen) (e:=take) (room.down (by omega)) (layout 5 (by decide)) load fit
    have pos : Place y.env a d R w (n-1) k i j :=
      ⟨setup.more .seen (by simp) _,hold (one_bound sk) (by decide),
        hold ix (by decide),hold jx (by decide),by omega,q.col⟩
    let f₀ := put file.main .gram 0 d k (α k)
    have save : Exec y.main y.env leave f₀ 5 :=
      .store zero_read (var_read pos.target) (var_read pos.rem) (var_read (by
         change atReg (bind g.env .seen (α k)) .seen (α k)
         simp [atReg,bind,WordRAM.decode fit]))
    have sub₃ := putMem (C:=C) (I:=I) (σ:=σ) (file:=y) (p:=pc+6) (cmd:=leave)
      (room.down (by omega)) (layout 6 (by decide)) save
    obtain ⟨ρ',i',j',moved,next⟩:=advance (C:=C) (I:=I) (σ:=σ) (file:={y with main:=f₀})
      (p:=pc+7) (room.down (by omega)) (layout 7 (by decide)) (layout 8 (by decide)) pos hi
    rw [show n-1+1=n by omega] at next
    have jump:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:={y with main:=f₀,env:=ρ'})
      (pc:=pc+9) (dest:=pc+3) (room.down (by omega)) (layout 9 (by decide))
    have add:=paid.store q.target.small size (by omega) fit
      (by simp [Reopen.Gauge.Word.pad,show k<n by omega])
    obtain ⟨out,ev,finished,aux,ok⟩:=ih (file:={y with main:=f₀,env:=ρ'}) next tab add
    have now := Run.more no (.more sub₁ (.more sub₂ (.more sub₃ (moved.append (.more jump ev)))))
    refine ⟨out,?_,finished,aux,ok⟩
    rw [show 6+48*(k+1)=6+(5+(6+(6+(24+(1+(6+48*k)))))) by omega]
    exact now

theorem load (layout : Placed prog pc) (room : Small b (pc+10))
    (size : Small b (n+1)) (width : 0<w)
    (s : Setup file.env a d R w) (count : atReg file.env .terms n)
    (tab : Row file.aux a R w n α) (tag : Tagged sc (List.range n) X α) :
    ∃ out, Run C I prog (atPC σ file pc) (.step (atPC σ out (pc+10))) (14+48*n) ∧
      Frame file.main out.main n d ∧ Write.Stable file.main out.main ∧ out.aux=file.aux ∧
      Setup out.env a d R w ∧ Has sc out.main n d X := by
  let g:={file with env:=bind file.env .blk 0}
  let y:={g with env:=bind g.env .dig 0}
  let f₀:=put file.main .gram 0 d n 0
  have t₁:=putZero (C:=C) (I:=I) (σ:=σ) (file:=file) (l:=.blk) (p:=pc)
    (room.down (by omega)) (layout 0 (by decide))
  have t₂:=putZero (C:=C) (I:=I) (σ:=σ) (file:=g) (l:=.dig) (p:=pc+1)
    (room.down (by omega)) (layout 1 (by decide))
  have pos : Place y.env a d R w n n 0 0 :=
    ⟨(s.more .blk (by simp) _).more .dig (by simp) _,hold (hold count (by decide)) (by decide),
      hold (one_bound small_zero) (by decide),one_bound small_zero,by simp,width⟩
  have op : Exec y.main y.env guard f₀ 5 :=
    .store zero_read (var_read pos.target) (var_read pos.rem) zero_read
  have t₃:=putMem (C:=C) (I:=I) (σ:=σ) (file:=y) (p:=pc+2) (cmd:=guard)
    (room.down (by omega)) (layout 2 (by decide)) op
  have start : Done file.main file.main n d (n+1) α :=
    ⟨Frame.refl,Write.Stable.refl,fun _ a b=>False.elim (by omega)⟩
  have began:=start.store s.target.small size (Nat.lt_succ_self _) fits_zero (by simp [Word.pad])
  obtain ⟨out,ev,done,aux,ok⟩:=iterate (C:=C) (I:=I) (σ:=σ) (file:={y with main:=f₀})
    layout room size pos tab began
  refine ⟨out,?_,done.toFrame,done.toStable,aux,ok,?_⟩
  · rw [show 14+48*n=1+(1+(6+(6+48*n))) by omega]
    exact .more t₁ (.more t₂ (.more t₃ ev))
  refine ⟨Word.pad n α,⟨s.target.small,fun i m=>done.digits i (Nat.zero_le _) m,?_⟩,
    _,tag,Word.lowCode n α⟩
  intro i _;unfold Word.pad;split
  next lt=>exact tab.size _ lt
  omega

#print axioms load
end Gather
end Salary
end WordRAM.Native.Low32

