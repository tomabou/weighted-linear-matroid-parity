import WordGaugeExtend
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

structure Full (sc : Scalars P) (h : Mem b) (n i : Nat) (p : Lex P) : Prop
    extends Has sc h n i p where
  bounds : Range h n i

theorem Full.shift (a : Full sc old n i p) (fr : Frame old h n m) (hi : i<m) :
    Full sc h n i p := by
  refine ⟨a.toHas.kept fr hi,fun d hd=>?_⟩
  rw [fr.data i hi d (by omega)]
  exact a.bounds d hd

theorem nextPair (regs : Registers ρ n r m) (prev : Fast old h ρ n r t) (lt : t<m)
    (op : Op old (r+t) i j s) (hi : i<r+t) (hj : j<r+t)
    (a : Has sc h n i p) (c : Has sc h n j q) :
    ∃ h', Fast old h' ρ n r (t+1) ∧ Frame h h' n (r+t) ∧
      Full sc h' n (r+t) (price p q s) := by
  obtain ⟨α,ea,v⟩ := a.present
  obtain ⟨β,ec,w⟩ := c.present
  have sm := regs.length.small.down (Nat.le_of_lt lt)
  have args : Args (bind ρ .old t) n r t :=
    ⟨⟨one_saved regs.one (by decide),one_saved regs.neg (by decide),regs.space⟩,
     one_saved regs.start (by decide),one_bound sm,one_saved regs.span (by decide)⟩
  obtain ⟨y,q,run,fr,out,bnd⟩ := append args (prev.op op) hi hj ea ec
  obtain ⟨_,steps,cost⟩ := prev.prog
  refine ⟨y,⟨?_,_,.step steps sm run,?_⟩,fr,⟨⟨_,out,normalize v w ea.bound ec.bound op.pm⟩,?_⟩⟩
  · exact ⟨fun i hi k hk => (fr.data i (by omega) k hk).trans (prev.data i hi k hk),
      fun i k => (fr.tape i k).trans (prev.tape i k), fr.other.trans prev.other⟩
  · rw [Nat.mul_succ];omega
  intro d hd
  rw [out.read d (by omega)]
  unfold canonical WordRelative.balanced
  omega


def count (x : Sheet F P) := steps x.book (axes x)+2*x.book.cs.length

theorem stage (ok : Ready sc u x) (tape : Tape old x.book (axes x) Ingest.dir r)
    (reg : Registers ρ n r (count x))
    (pre : InputAt sc n x old dir r 0)
    (t : Nat) (lt : t≤x.book.cs.length) :
    ∃ h,Fast old h ρ n r (2*t) ∧ PriceAt sc x.book h n r t := by
  induction t with
  | zero => exact ⟨old,Fast.start _ _ _ _,fun _=>pre.zero⟩
  | succ t ih =>
    obtain ⟨h,fast,val⟩ := ih (by omega)
    have st := ok.state.mounted.st
    have mk := key_mem lt
    obtain ⟨mi,mj⟩ := st.escrow.axes mk
    obtain ⟨hi,ai⟩ := pre.base _ mi
    obtain ⟨hj,aj⟩ := pre.base _ mj
    have room : 2*t+1<count x := by unfold count steps;omega
    obtain ⟨h₁,step₁,fr₁,q⟩ := Fast.next reg fast (by omega) (tape.links _ lt) (by omega)
      (by omega) (ai.kept fast.toFrame hi) (aj.kept fast.toFrame hj)
    change Has sc h₁ n (r+2*t) (x.book.p _+x.book.p _) at q
    rw [st.escrow.due _ mk] at q
    obtain ⟨low,up⟩ := val (tip x.book (key x.book t))
    have op := tape.roll _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨h₂,step₂,fr₂,c⟩ := Fast.next reg step₁ room op (by omega) (by omega) (up.kept fr₁ low) q
    rw [show 2*(t+1)=2*t+1+1 by omega]
    refine ⟨h₂,step₂,fun i=>?_⟩
    rw [pay lt,top]
    split
    next on =>
      rw [prior (Slice.docket st ok.state.mounted.stock.cab) lt on]
      exact ⟨by omega,c⟩
    obtain ⟨a,z⟩ := val i
    exact ⟨by omega,(z.kept fr₁ a).kept fr₂ (by omega)⟩

theorem leavesFull (tape : Tape old x.book (axes x) dir r)
    (reg : Registers ρ n r (count x))
    (pre : InputAt sc n x old dir r 0)
    (fast : Fast old h ρ n r (2*x.book.cs.length))
    (val : PriceAt sc x.book h n r x.book.cs.length)
    (t : Nat) (lt : t≤(axes x).length) :
    ∃ y,Fast old y ρ n r (2*x.book.cs.length+t) ∧ Frame h y n (r+2*x.book.cs.length) ∧
      ∀ j<t,Full sc y n (addr x.book r j) (H x.book (atAxis (axes x) j)) := by
  induction t with
  | zero => exact ⟨h,fast,Frame.refl,fun _ m=>False.elim (Nat.not_lt_zero _ m)⟩
  | succ t ih =>
    obtain ⟨y,step,frame,all⟩ := ih (by omega)
    obtain ⟨hi,pi⟩ := pre.base _ (axis_mem lt)
    change dir (atAxis (axes x) t)<r at hi
    obtain ⟨hj,q⟩ := val (atAxis (axes x) t)
    have op := tape.leaf _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨z,next,fr,c⟩ := nextPair reg step (by unfold count steps;omega) op (by omega) (by omega)
      (pi.kept step.toFrame hi) (q.kept frame hj)
    refine ⟨z,next,frame.compose (fr.shorter (by omega)),?_⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with earlier|rfl
    · exact (all j earlier).shift fr (by unfold addr;omega)
    unfold paid at c
    rw [List.take_length] at c
    rw [addr,Nat.add_assoc]
    exact c


#print axioms leavesFull
end WordRAM.Native.Low32.Flat.Balanced
