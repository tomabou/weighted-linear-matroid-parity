import WordLowGenerate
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

/-- The low-limb inspector never forms a signed residue of an unbounded
integer. Each table is a fixed 67-entry Expr independent of the input. -/
def delta (d : Expr) : Expr :=
  .add (.load .gram .zero (.reg .ti) d) (.mul (.reg .scale) (.load .gram .zero (.reg .tj) d))

def earlier : Expr := .test (.reg .dig) .zero (delta (.add (.reg .dig) (.reg .scale)))
def priorDigit : Expr := table out earlier (-33) 67
def takeDigit : Expr := table balanced (.add (delta (.reg .dig)) (.reg .seen)) (-33) 67
def inspect : List Code := [.compute false .seen priorDigit,.compute false .hit takeDigit]

structure Read (ρ : Env b) (i j k : Nat) : Prop extends Const ρ where
  left : atReg ρ .ti i
  right : atReg ρ .tj j
  pos : atReg ρ .dig k

theorem Read.observe (reg : Read ρ i j k) {d : Expr} (index : Eval h ρ d t r)
    (u : -16≤get h .gram 0 i t ∧ get h .gram 0 i t≤16)
    (v : -16≤get h .gram 0 j t ∧ get h .gram 0 j t≤16) :
    Eval h ρ (delta d) (get h .gram 0 i t-get h .gram 0 j t) (2*r+9) := by
  rw [show get h .gram 0 i t-get h .gram 0 j t=
    get h .gram 0 i t + -1*get h .gram 0 j t by omega,show 2*r+9=(1+1+r+1)+(1+(1+1+r+1)+1)+1 by omega]
  exact .add (.load zero_read (var_read reg.left) index)
    (.mul (var_read reg.neg) (.load zero_read (var_read reg.right) index) (reg.fits (by omega)))
    (reg.fits (by omega))

def diff (h : Mem b) (i j t : Nat) := get h .gram 0 i t-get h .gram 0 j t

theorem Read.older (reg : Read ρ i j k) (lt : k<n)
    (u : Within n (get h .gram 0 i) 16)
    (v : Within n (get h .gram 0 j) 16) :
    ∃ q, Eval h ρ priorDigit (prior (diff h i j) k) q ∧ q≤6000 ∧
      -1≤prior (diff h i j) k ∧ prior (diff h i j) k≤1 := by
  have size (z : Int) : -16≤out z ∧ out z≤16 := by unfold out; split <;>omega
  cases k with
  | zero =>
    have t : Eval h ρ earlier 0 3 := .yes (var_read reg.pos) .zero
    obtain ⟨_,val,bnd⟩ := reg.lookup t out size (-33) (n:=67) (by decide)
    exact ⟨_,val,by omega,by rw [prior];decide,by rw [prior];decide⟩
  | succ k =>
    have addr := reg.pos.small.down (show k≤k+1 by omega)
    have idx : Eval h ρ (.add (.reg .dig) (.reg .scale)) k 3 := by
      have eq : ((k+1:Nat):Int) + -1=k := by omega
      have e := Eval.add (h:=h) (var_read reg.pos) (var_read reg.neg) (by rw [eq];exact nat_fits addr)
      rwa [eq] at e
    have a := u k (by omega)
    have b := v k (by omega)
    have val : Eval h ρ earlier (diff h i j k) 17 := .no (var_read reg.pos) (by omega) (reg.observe idx a b)
    have bound : -32≤diff h i j k ∧ diff h i j k≤32 := by unfold diff;omega
    obtain ⟨_,ok,cost⟩ := reg.lookup val out size (-33) (n:=67) (by omega)
    rw [out,ite_eq_left (by omega)] at ok
    rw [prior]
    exact ⟨_,ok,by omega,by omega,by omega⟩

theorem Read.extract (reg : Read ρ i j k) (lt : k<n)
    (u : Within n (get h .gram 0 i) 16)
    (v : Within n (get h .gram 0 j) 16) :
    let c := prior (diff h i j) k
    let y := localDigit (diff h i j) k
    ∃ q l, Eval h ρ priorDigit c q ∧ Fits b c ∧
      Eval h (bind ρ .seen c) takeDigit y l ∧ Fits b y ∧ q+l≤12000 := by
  intro c y
  obtain ⟨_,ear,cost,lo,hi⟩ := reg.older lt u v
  have fit : Fits b c := reg.fits (by dsimp [c];omega)
  have adj : Read (bind ρ .seen c) i j k := by
    obtain ⟨⟨a,z,g⟩,l,r,p⟩ := reg
    refine ⟨⟨?_,?_,g⟩,?_,?_,?_⟩ <;> simp_all only [atReg,bind] <;> assumption
  have acc : atReg (bind ρ .seen c) .seen c := by simp [atReg,bind,decode fit]
  have x := u k lt
  have z := v k lt
  have s : -33≤diff h i j k+c ∧ diff h i j k+c≤33 := by dsimp [c,diff] at *;omega
  have raw : Eval h (bind ρ .seen c) (.add (delta (.reg .dig)) (.reg .seen))
      (diff h i j k+c) 13 :=
    .add (adj.observe (var_read adj.pos) x z) (var_read acc) (adj.fits (by omega))
  obtain ⟨_,ok,fee⟩ := adj.lookup raw balanced (fun z=>by unfold balanced;omega) (-33) (n:=67) (by omega)
  exact ⟨_,_,ear,fit,ok,adj.fits (by unfold y localDigit balanced;omega),by omega⟩

theorem runProbe (bank : LowBank sc n w (image file.main t₀ r))
    (a : Docket w) (mk : k∈w.cs) (on : w.sets k i=true)
    (reg : Read file.env (loc t₀ r i) (loc t₀ r (tip w k)) j) (lt : j<n)
    (line : fetch code σ=.compute false .seen priorDigit)
    (line₁ : fetch code (next σ)=.compute false .hit takeDigit) :
    ∃ c cost, Run C I code ⟨σ,file⟩
      (.step ⟨next (next σ),{file with env:=bind (bind file.env .seen c) .hit (WordOrbit.Raw.probe w (image file.main t₀ r) k i j)}⟩) cost ∧
      Fits b (WordOrbit.Raw.probe w (image file.main t₀ r) k i j) ∧ cost ≤12004 := by
  have p := (bank.mem _ mk _ on).2
  have q := (bank.mem _ mk _ (a.both mk).1).2
  obtain ⟨t₁,t₂,test,fit,val,lim,le⟩ := reg.extract (h:=file.main) lt p q
  let c := prior (difference w (image file.main t₀ r) k i) j
  refine ⟨c,_,.more (p:=t₁+2) (q:=t₂+2) (s':=⟨next σ,{file with env:=bind file.env .seen c}⟩) ?_
    (.one ?_),lim,?_⟩
  · unfold Tick;rw [line]; exact .compute test fit
  · unfold Tick;rw [line₁]; exact .compute val lim
  omega

theorem routeDigit (bank : LowBank sc n w (image file.main t₀ r))
    (a : Docket w) (mk : k∈w.cs) (on : w.sets k i=true)
    (tag : Tagged sc (List.range n) (WordOrbit.Raw.relPrice w k i) α) (small : Within n α 14)
    (reg : Read file.env (loc t₀ r i) (loc t₀ r (tip w k)) j) (lt : j<n)
    (line : fetch code σ=.compute false .seen priorDigit)
    (line₁ : fetch code (next σ)=.compute false .hit takeDigit) :
    ∃ c cost, Run C I code ⟨σ,file⟩
      (.step ⟨next (next σ),{file with env:=bind (bind file.env .seen c) .hit (α j)}⟩) cost ∧
      Fits b (α j) ∧ cost ≤12004 := by
  rw [←bank.read a mk on tag small _ lt]
  exact runProbe bank a mk on reg lt line line₁

#print axioms routeDigit
end WordRAM.Native.Low32
