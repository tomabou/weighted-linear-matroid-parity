import WordLowWrite
import WordTreeContact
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

open WordTree (Tree names leaves chain)
open Reopen Reopen.Gauge
variable {w : Books P} {t₀ : Tree} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

namespace Flat
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}
open ParityShieldPort (depth)

variable {a : Expr} {c D : Nat}

structure Regime (ρ : Env b) (w : Books P) (xs : List Nat) (n r : Nat) : Prop
    extends Registers ρ n r (steps w xs) where
  cuts : atReg ρ .tj w.cs.length
  work : atReg ρ .terms xs.length
  room : Small b (r+steps w xs)
  pos : 0<r

theorem Regime.set (reg : Regime ρ w xs n r) (sm : Small b t) :
    At (bind ρ .old t) r w.cs.length t :=
  ⟨⟨one_saved reg.one (by decide),one_saved reg.neg (by decide),reg.space⟩,
    one_saved reg.start (by decide),one_saved reg.cuts (by decide),one_bound sm⟩

def processed (h : Mem b) (w : Books P) (dir : Nat→Nat) (r t : Nat) :=
  ∀j<t, LinksAt h w dir r j ∧ RollAt h w r j

theorem stageCuts (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Regime ρ x.book (axes x) n r) (t : Nat) (le : t≤x.book.cs.length) :
    ∃ h q,Steps old ρ .old writeCut t h q ∧ Clean old h ∧ processed h x.book dir r t ∧
      q≤1+(103+30*x.book.cs.length)*t := by
  induction t with
  | zero => exact ⟨old,1,.start,.refl,fun _ m=>False.elim (Nat.not_lt_zero _ m),by omega⟩
  | succ t ih =>
    obtain ⟨h,q,prev,c,p,bnd⟩ := ih (by omega)
    have sm := reg.cuts.small.down (show t≤x.book.cs.length by omega)
    obtain ⟨y,_,run,fr,same,link,pay,fee⟩ := write_cut ok (reg.set sm) (c.data reg.space data)
      reg.pos (reg.room.down (by unfold steps;omega)) le
    refine ⟨y,_,.step prev sm run,c.trans fr,?_,by rw [Nat.mul_succ];omega⟩
    intro j mj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with prior|rfl
    · exact ⟨same (by omega) (p j prior).1, same (by omega) (p j prior).2⟩
    exact ⟨link,pay⟩

theorem stageLeaves (data : Index old w xs dir r) (reg : Regime ρ w xs n r)
    (init : processed old w dir r w.cs.length) (t : Nat) (le : t≤xs.length) :
    ∃ h q,Steps old ρ .old writeAxis t h q ∧ Clean old h ∧ processed h w dir r w.cs.length ∧
      (∀j<t,LeafAt h w xs dir r j) ∧ q≤1+(103+30*w.cs.length)*t := by
  induction t with
  | zero => exact ⟨old,1,.start,.refl,init,fun _ m=>False.elim (Nat.not_lt_zero _ m),by omega⟩
  | succ t ih =>
    obtain ⟨h,q,prev,c,p,cells,bnd⟩ := ih (by omega)
    have sm := reg.work.small.down (show t≤xs.length by omega)
    obtain ⟨y,_,run,fr,same,leaf,fee⟩ := write_leaf (reg.set sm) (c.data reg.space data)
      reg.pos reg.room le
    refine ⟨y,_,.step prev sm run,c.trans fr,?_,?_,by rw [Nat.mul_succ];omega⟩
    · intro j mj
      exact ⟨same (by omega) (p j mj).1,same (by omega) (p j mj).2⟩
    intro j mj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with prior|rfl
    · exact same (by omega) (cells j prior)
    exact leaf

theorem program (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Regime ρ x.book (axes x) n r) :
    ∃ h q, Exec old ρ schedule h q ∧ Clean old h ∧ Tape h x.book (axes x) dir r ∧
      q≤8+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length) := by
  obtain ⟨h,_,run,cl,pre,cap⟩ := stageCuts ok data reg _ (Nat.le_refl _)
  obtain ⟨y,_,ev,keep,parts,rows,fee⟩ := stageLeaves (cl.data reg.space data) reg pre _ (Nat.le_refl _)
  exact ⟨y,_,.both (.loop (var_read reg.cuts) run) (.loop (var_read reg.work) ev),
    cl.trans keep,⟨fun _ m=>(parts _ m).1,fun _ m=>(parts _ m).2,rows⟩,by rw [Nat.mul_add];omega⟩

def physical (x : Sheet F P) (r i : Nat) := addr x.book r ((axes x).idxOf i)
def buffer (h : Mem b) (x : Sheet F P) (r i : Nat) := get h .gram 0 (physical x r i)

theorem stored (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Regime ρ x.book (axes x) n r) (pre : InputAt sc n x old dir r 0) :
    ∃ h q, Exec old ρ (.both schedule batch) h q ∧ h .digit=old .digit ∧ InputAt sc n x h dir r 0 ∧
      (∀i∈axes x, physical x r i<r+steps x.book (axes x) ∧
        Has sc h n (physical x r i) (H x.book i)) ∧
      LowBank sc n x.book (buffer h x r) ∧
      q≤12+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+
        (12+14220*(n+1))*steps x.book (axes x) := by
  obtain ⟨g,_,gen,clean,tape,fee⟩ := program ok data reg
  have init : InputAt sc n x g dir r 0 :=
    ⟨fun i mi=>⟨(pre.base i mi).1,clean.keep (pre.base i mi).2⟩,pre.zero.1,clean.keep pre.zero.2⟩
  obtain ⟨h,fast,v⟩ := cuts ok tape reg.toRegisters init _ (Nat.le_refl _)
  obtain ⟨y,full,_,packed⟩ := leaves tape reg.toRegisters init fast v _ (Nat.le_refl _)
  obtain ⟨_,ev,cap⟩ := full.finish reg.toRegisters
  have axis (i : Nat) (mi : i∈axes x) :
      physical x r i<r+steps x.book (axes x) ∧ Has sc y n (physical x r i) (H x.book i) := by
    have lt := List.idxOf_lt_length_iff.mpr mi
    have h := packed _ lt
    rw [atAxis,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_idxOf lt] at h
    exact ⟨by unfold physical addr steps;omega,h⟩
  refine ⟨y,_,.both gen ev,full.other.trans clean.other.symm,?_,axis,⟨?_⟩,by omega⟩
  · exact ⟨fun i mi=>⟨(init.base i mi).1,(init.base i mi).2.kept full.toFrame (init.base i mi).1⟩,
      init.zero.1, init.zero.2.kept full.toFrame init.zero.1⟩
  intro k mk i on
  exact (axis _ (ok.state.mounted.st.escrow.loc.scope _ mk _ on)).2.physical

def allowance (n : Nat) := 13+(103+60*n)*(8*n)+(12+14220*(n+1))*(10*n)

theorem bill (en : Enabled T sc u x) :
    12+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+
        (12+14220*(grand u+1))*steps x.book (axes x)+1 ≤ allowance (grand u) := by
  obtain ⟨ok,_,_,_,_,act⟩ := en.reached.authorized
  have small := act.hist.place.bound act.hist.valid.final ok.state.mounted.st.escrow.unique
  have eq : (axes x).length=2*(grand u+x.book.cs.length) :=
    RoundState.countAxes ok.state.mounted.st ok.state.even
  have a := Nat.mul_le_mul (show 103+30*x.book.cs.length≤103+60*grand u by omega)
    (show x.book.cs.length+(axes x).length≤8*grand u by omega)
  have b := Nat.mul_le_mul_left (12+14220*(grand u+1))
    (show steps x.book (axes x)≤10*grand u by unfold steps;omega)
  unfold allowance;omega

theorem compute (en : Enabled T sc u x)
    (data : Index file.main x.book (axes x) dir r)
    (reg : Regime file.env x.book (axes x) (grand u) r)
    (pre : InputAt sc (grand u) x file.main dir r 0)
    (inst : fetch code σ=.execute false (.both schedule batch)) :
    ∃ h q,Run C I code ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) q ∧
      h .digit=file.main .digit ∧ InputAt sc (grand u) x h dir r 0 ∧
      (∀i∈axes x, physical x r i<r+steps x.book (axes x) ∧
        Has sc h (grand u) (physical x r i) (H x.book i)) ∧
      LowBank sc (grand u) x.book (buffer h x r) ∧ q≤allowance (grand u) := by
  obtain ⟨h,t,ev,unchanged,raw,out,bank,le⟩ := stored en.reached.authorized.1 data reg pre
  refine ⟨h,t+1,.one ?_,unchanged,raw,out,bank,by have := bill en;omega⟩
  unfold Tick;rw [inst];exact .execute ev
theorem runProbe (bank : LowBank sc n x.book (buffer file.main x r))
    (a : Docket x.book) (mk : k∈x.book.cs) (on : x.book.sets k i=true)
    (reg : Read file.env (physical x r i) (physical x r (tip x.book k)) j) (lt : j<n)
    (line : fetch code σ=.compute false .seen priorDigit)
    (line₁ : fetch code (next σ)=.compute false .hit takeDigit) :
    ∃ c cost, Run C I code ⟨σ,file⟩
      (.step ⟨next (next σ),{file with env:=bind (bind file.env .seen c) .hit (WordOrbit.Raw.probe x.book (buffer file.main x r) k i j)}⟩) cost ∧
      Fits b (WordOrbit.Raw.probe x.book (buffer file.main x r) k i j) ∧ cost ≤12004 := by
  have p := (bank.mem _ mk _ on).2
  have q := (bank.mem _ mk _ (a.both mk).1).2
  obtain ⟨t₁,t₂,test,fit,val,lim,le⟩ := reg.extract (h:=file.main) lt p q
  let c := WordOrbit.Raw.prior (difference x.book (buffer file.main x r) k i) j
  refine ⟨c,_,.more (p:=t₁+2) (q:=t₂+2) (s':=⟨next σ,{file with env:=bind file.env .seen c}⟩) ?_
    (.one ?_),lim,?_⟩
  · unfold Tick;rw [line]; exact .compute test fit
  · unfold Tick;rw [line₁]; exact .compute val lim
  omega

theorem routeDigit (bank : LowBank sc n x.book (buffer file.main x r))
    (a : Docket x.book) (mk : k∈x.book.cs) (on : x.book.sets k i=true)
    (tag : Tagged sc (List.range n) (WordOrbit.Raw.relPrice x.book k i) α) (small : Within n α 14)
    (reg : Read file.env (physical x r i) (physical x r (tip x.book k)) j) (lt : j<n)
    (line : fetch code σ=.compute false .seen priorDigit)
    (line₁ : fetch code (next σ)=.compute false .hit takeDigit) :
    ∃ c cost, Run C I code ⟨σ,file⟩
      (.step ⟨next (next σ),{file with env:=bind (bind file.env .seen c) .hit (α j)}⟩) cost ∧
      Fits b (α j) ∧ cost ≤12004 := by
  rw [←bank.read a mk on tag small _ lt]
  exact runProbe bank a mk on reg lt line line₁

#print axioms routeDigit
#print axioms compute
end Flat
end WordRAM.Native.Low32
