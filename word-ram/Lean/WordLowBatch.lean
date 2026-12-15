import WordLow32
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

structure Frame (old h : Mem b) (n m : Nat) : Prop where
  data : ∀ i<m,∀ k<n+1,get h .gram 0 i k=get old .gram 0 i k
  tape : ∀ i k,get h .gram 1 i k=get old .gram 1 i k
  other : h .digit=old .digit

theorem Frame.refl : Frame old old n m := ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,rfl⟩
theorem Frame.trans (p : Frame old h n m) {h' : Mem b} (q : Frame h h' n (m+1)) :
    Frame old h' n m :=
  ⟨fun i hi k hk => (q.data _ (by omega : i<m+1) _ hk).trans (p.data _ hi k hk),
    fun i k => (q.tape i k).trans (p.tape i k),q.other.trans p.other⟩

theorem Frame.word (p : Frame old h n m) (hi : i<m) (a : WordAt old n i α) : WordAt h n i α :=
  ⟨a.addr,fun k hk => (p.data _ hi k hk).trans (a.read _ hk),a.bound⟩
theorem Frame.op (p : Frame old h n m) {l : Nat} (u : Op old l i j s) : Op h l i j s :=
  ⟨u.base,(p.tape _ _).trans u.left,(p.tape _ _).trans u.right,(p.tape _ _).trans u.op,u.pm⟩

theorem Frame.clear (h : Mem b) (n m : Nat) : Frame h (put h .coeff 0 0 0 v) n m := by
  refine ⟨?_,?_,?_⟩
  · intro;intro;intro;intro;simp [get,put]
  · intro;intro;simp [get,put]
  funext i j k;simp [put]

structure Partial (old h : Mem b) (n m k : Nat) (γ : Nat→Int) : Prop extends Frame old h n m where
  bits : ∀ l<k,get h .gram 0 m l=canonical γ l
  acc : get h .coeff 0 0 0=carry γ k

theorem Partial.save (p : Partial old h n (r+t) k γ) (sm : Small b (r+t))
    (sn : Small b (n+1)) (space : Small b 66) (lt : k<n+1) :
    let h' := put h .gram 0 (r+t) k (canonical γ k)
    Partial old h' n (r+t) k γ ∧
    Partial old (put h' .coeff 0 0 0 (carry γ (k+1))) n (r+t) (k+1) γ := by
  let h' := put h .gram 0 (r+t) k (canonical γ k)
  have fit : Fits b (canonical γ k) := space.down (by have := size γ n k lt;omega)
  have grow : Fits b (carry γ (k+1)) := space.down (by have := limited γ (k+1);omega)
  have data (i : Nat) (hi : i<r+t) (d : Nat) (hd : d<n+1) :
      get h' .gram 0 i d = get old .gram 0 i d := by
    rw [←p.data i hi d hd]
    unfold h'
    rw [read_put _ _ _ small_zero (sm.down (Nat.le_of_lt hi)) (sn.down (Nat.le_of_lt hd)) _ _ _ fit]
    exact ite_eq_right (by omega)
  have tape (i d : Nat) : get h' .gram 1 i d=get old .gram 1 i d := by
    rw [←p.tape i d]
    have one : Small b 1 := space.down (by decide)
    simp [get,h',put,idx_eq one]
  have more : h' .digit=old .digit := by
    rw [←p.other];funext i j d;simp [h',put]
  have bits (l : Nat) (hl : l<k) : get h' .gram 0 (r+t) l=canonical γ l := by
    rw [←p.bits _ hl]
    unfold h'
    rw [read_put _ _ _ small_zero sm (sn.down (by omega : l≤n+1)) _ _ _ fit]
    exact ite_eq_right (by omega)
  have saved : get h' .coeff 0 0 0=carry γ k := by
    simpa [h',get,put] using p.acc
  have u : Partial old h' n (r+t) k γ := ⟨⟨data,tape,more⟩,bits,saved⟩
  have clear : Frame h' (put h' .coeff 0 0 0 (carry γ (k+1))) n (r+t+1) := Frame.clear _ _ _
  refine ⟨u,⟨u.toFrame.trans clear,?_,written small_zero small_zero small_zero grow⟩⟩
  intro l hl
  rw [clear.data _ (by omega : r+t<r+t+1) _ (by omega : l<n+1)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with low|rfl
  · exact bits _ low
  exact written small_zero sm (sn.down (by omega)) fit

theorem step (p : Args ρ n r t) (init : Op old (r+t) i j s)
    (hi : i<r+t) (hj : j<r+t) (a : WordAt old n i α) (c : WordAt old n j β)
    (v : Partial old h n (r+t) k (combine α β s)) (lt : k<n+1) :
    ∃ h' q, Exec h (bind ρ .dig k) cycle h' q ∧
      Partial old h' n (r+t) (k+1) (combine α β s) ∧ q ≤14210 := by
  have u := p.set k
  have idx := one_bound (ρ:=ρ) (i:=.dig) (p.span.small.down (show k≤n+1 by omega))
  have op := v.toFrame.op init
  obtain ⟨_,_,eg,_,sg,_⟩ := u.values op idx lt (v.word hi a) (v.word hj c) v.acc
  obtain ⟨mid,done⟩ := v.save init.base p.span.small p.space lt
  obtain ⟨_,_,_,ec,_,scost⟩ := u.values (mid.op init) idx lt (mid.word hi a) (mid.word hj c) mid.acc
  exact ⟨_,_,.both (.store zero_read (u.slot op) (var_read idx) eg)
    (.store zero_read zero_read zero_read ec),done,by omega⟩

theorem work (p : Args ρ n r t) (init : Op old (r+t) i j s)
    (hi : i<r+t) (hj : j<r+t) (a : WordAt old n i α) (c : WordAt old n j β)
    (start : Partial old h n (r+t) 0 (combine α β s)) (k : Nat) (le : k≤n+1) :
    ∃ h' q, Steps h ρ .dig cycle k h' q ∧ Partial old h' n (r+t) k (combine α β s) ∧
      q ≤1+14220*k := by
  induction k with
  | zero => exact ⟨_,_,.start,start,by omega⟩
  | succ k ih =>
    obtain ⟨_,_,prev,cur,bnd⟩ := ih (by omega)
    obtain ⟨_,_,next,done,bound⟩ := step p init hi hj a c cur le
    exact ⟨_,_,.step prev (p.span.small.down (by omega)) next,done,by omega⟩

theorem append (p : Args ρ n r t) (init : Op old (r+t) i j s)
    (hi : i<r+t) (hj : j<r+t) (a : WordAt old n i α) (c : WordAt old n j β) :
    ∃ h' q, Exec old ρ row h' q ∧ Frame old h' n (r+t) ∧
      WordAt h' n (r+t) (canonical (combine α β s)) ∧ q≤9+14220*(n+1) := by
  have start : Partial old (put old .coeff 0 0 0 0) n (r+t) 0 (combine α β s) :=
    ⟨Frame.clear _ _ _,fun _ l=>False.elim (Nat.not_lt_zero _ l),
      written small_zero small_zero small_zero fits_zero⟩
  obtain ⟨_,_,run,after,bnd⟩ := work p init hi hj a c start _ (Nat.le_refl _)
  exact ⟨_,_,.both (.store zero_read zero_read zero_read .zero) (.loop (var_read p.span) run),
    after.toFrame,⟨init.base,after.bits,size _ _⟩,by omega⟩

structure Has (sc : Scalars P) (h : Mem b) (n i : Nat) (X : Lex P) : Prop where
  present : ∃ α, WordAt h n i α ∧ Shadow sc n X α

theorem Has.kept (val : Has sc old n i X) (p : Frame old h n m) (hi : i<m) : Has sc h n i X := by
  obtain ⟨a,x,v⟩ := val.present
  exact ⟨_,p.word hi x,v⟩

structure Fast (old h : Mem b) (ρ : Env b) (n r t : Nat) : Prop extends Frame old h n r where
  prog : ∃ q, Steps old ρ .old row t h q ∧ q≤1+(12+14220*(n+1))*t

structure Registers (ρ : Env b) (n r m : Nat) : Prop extends Const ρ where
  start : atReg ρ .outer r
  length : atReg ρ .ti m
  span : atReg ρ .inner (n+1)

theorem Fast.start (old : Mem b) (ρ : Env b) (n r : Nat) : Fast old old ρ n r 0 :=
  ⟨Frame.refl,1,.start,by omega⟩

theorem Fast.next (regs : Registers ρ n r m) (prev : Fast old h ρ n r t) (lt : t<m)
    (op : Op old (r+t) i j s) (hi : i<r+t) (hj : j<r+t)
    (a : Has sc h n i X) (c : Has sc h n j Y) :
    ∃ h', Fast old h' ρ n r (t+1) ∧ Frame h h' n (r+t) ∧
      Has sc h' n (r+t) (price X Y s) := by
  obtain ⟨α,ea,v⟩ := a.present
  obtain ⟨β,ec,w⟩ := c.present
  have sm := regs.length.small.down (Nat.le_of_lt lt)
  have args : Args (bind ρ .old t) n r t :=
    ⟨⟨one_saved regs.one (by decide),one_saved regs.neg (by decide),regs.space⟩,
     one_saved regs.start (by decide),one_bound sm,one_saved regs.span (by decide)⟩
  obtain ⟨y,q,run,fr,out,bnd⟩ := append args (prev.op op) hi hj ea ec
  obtain ⟨_,steps,cost⟩ := prev.prog
  refine ⟨y,⟨?_,_,.step steps sm run,?_⟩,fr,⟨_,out,normalize v w ea.bound ec.bound op.pm⟩⟩
  · exact ⟨fun i hi k hk => (fr.data i (by omega) k hk).trans (prev.data i hi k hk),
      fun i k => (fr.tape i k).trans (prev.tape i k), fr.other.trans prev.other⟩
  rw [Nat.mul_succ]
  omega

theorem Fast.finish (regs : Registers ρ n r m) (q : Fast old h ρ n r m) :
    ∃ c, Exec old ρ batch h c ∧ c≤4+(12+14220*(n+1))*m := by
  obtain ⟨_,run,le⟩ := q.prog
  exact ⟨_,.loop (var_read regs.length) run,by omega⟩

#print axioms append
#print axioms Fast.next
#print axioms Fast.finish
end WordRAM.Native.Low32
