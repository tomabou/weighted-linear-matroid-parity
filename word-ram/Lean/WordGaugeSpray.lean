import WordGaugeTint
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

structure Figure where
  plus : Expr
  candidate : Expr
  idle : Expr

def cell (j : Nat) (z : Expr) := Cmd.store .gram (lit 8) (lit j) (.reg .inner) z
def Figure.cycle (g : Figure) :=
  Cmd.both (cell 15 g.plus) (.both (cell 17 g.candidate) (cell 16 g.idle))
def Figure.op (g : Figure) := Cmd.loop .inner (.reg .terms) g.cycle
def Figure.rate (g : Figure) := 162+load g.plus+load g.candidate+load g.idle

variable {form : Figure}

def Accept (h : Mem b) (i : Nat) (t : Tags) :=
  get h .gram 8 15 i=bit t.plus ∧ get h .gram 8 17 i=bit t.candidate ∧
    get h .gram 8 16 i=bit t.idle

structure UpTo (old h : Mem b) (n : Nat) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→∀z,x≠8 ∨ y<15 ∨ 17<y ∨ n≤z ∧ Small b z→
    get h .gram x y z=get old .gram x y z
  other : ∀a,a≠.gram→h a=old a

theorem UpTo.incl (a : UpTo old h n) (le : n≤m) : UpTo old h m :=
  ⟨fun x sx y sy z e=>a.gr x sx y sy z (by grind),a.other⟩

theorem UpTo.put (a : UpTo old h (i+1)) (l : 15≤j) (u : j≤17) (v : Int) :
    UpTo old (WordRAM.put h .gram 8 j i v) (i+1):=by
  have fr : Frame h (WordRAM.put h .gram 8 j i v) 8 j:=Frame.id.put _ _
  refine ⟨?_,fun _ e=>(fr.other _ e).trans (a.other _ e)⟩
  intro x sx y sy z e
  rw [←a.gr x sx y sy z e]
  have ne : ¬(x=8 ∧ y=j ∧ (idx b z).val=i):=by
    rintro ⟨rfl,rfl,e₀⟩
    obtain ⟨g,h⟩:=(e.resolve_left (by omega)).resolve_left (by omega) |>.resolve_left (by omega)
    rw [idx_eq h] at e₀;omega
  simp [get,WordRAM.put,idx_eq sx,idx_eq sy,ne]

def First (h : Mem b) (i : Nat) (t : Tags) := put h .gram 8 15 i (bit t.plus)
def Second (h : Mem b) (i : Nat) (t : Tags) := put (First h i t) .gram 8 17 i (bit t.candidate)
def Third (h : Mem b) (i : Nat) (t : Tags) := put (Second h i t) .gram 8 16 i (bit t.idle)

def Correct (g : Figure) (h : Mem b) (ρ : Env b) (i : Nat) (t : Tags) :=
  Reads h ρ g.plus (bit t.plus) ∧ Reads (First h i t) ρ g.candidate (bit t.candidate) ∧
    Reads (Second h i t) ρ g.idle (bit t.idle)

theorem fit (c : Const ρ) (B : Bool) : Fits b (bit B) := by
  unfold bit;split <;> exact c.fits (by omega)

theorem step (c : Const ρ) (si : atReg ρ .inner i) (h : Mem b) (t : Tags)
    (a : Correct form h ρ i t) :
    ∃d,Exec h ρ form.cycle (Third h i t) d ∧ d+3≤form.rate := by
  obtain ⟨⟨_,x,l⟩,⟨_,y,r⟩,⟨_,z,q⟩⟩:=a
  refine ⟨_,.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read si) x)
    (.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read si) y)
      (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read si) z)),?_⟩
  simp only [Int.natAbs_natCast,Figure.rate]
  omega

theorem written (c : Const ρ) (si : Small b i) (h : Mem b) (t : Tags) :
    Accept (Third h i t) i t ∧ ∀j<i,∀s,Accept h j s→Accept (Third h i t) j s:=by
  have rr (j : Nat) (sj : Small b j) (k : Nat) (sk : Small b k) :
      get (Third h i t) .gram 8 k j =
        if k=16 ∧ j=i then bit t.idle else if k=17 ∧ j=i then bit t.candidate else
          if k=15 ∧ j=i then bit t.plus else get h .gram 8 k j:=by
    unfold Third Second First
    rw [read_put _ _ _ (c.space.down (by decide)) sk sj _ _ _ (fit c t.idle),
        read_put _ _ _ (c.space.down (by decide)) sk sj _ _ _ (fit c t.candidate),
        read_put _ _ _ (c.space.down (by decide)) sk sj _ _ _ (fit c t.plus)]
    simp
  have all (j : Nat) (sj : Small b j) (s : Tags) :
      Accept (Third h i t) j s ↔
        (if j=i then bit t.plus else get h .gram 8 15 j)=bit s.plus ∧
        (if j=i then bit t.candidate else get h .gram 8 17 j)=bit s.candidate ∧
        (if j=i then bit t.idle else get h .gram 8 16 j)=bit s.idle:=by
    rw [Accept,rr _ sj _ (c.space.down (by decide)),rr _ sj _ (c.space.down (by decide)),
      rr _ sj _ (c.space.down (by decide))]
    simp
  refine ⟨(all i si t).mpr (by simp),?_⟩
  intro j m s ok
  rw [all j (si.down (by omega))]
  simp only [ite_eq_right (Nat.ne_of_lt m)]
  exact ok

def Data (h : Mem b) (N : Nat) (f : Nat→Tags) := ∀i<N,Accept h i (f i)

def Supplied (g : Figure) (h : Mem b) (ρ : Env b) (N : Nat) (f : Nat→Tags) :=
  ∀i<N,∀y,UpTo h y i→Correct g y (bind ρ .inner i) i (f i)

def Fees (h : Mem b) (ρ : Env b) (c : Cmd) (out : Mem b) (k : Nat) :=
  ∃q,Exec h ρ c out q ∧ q≤k

theorem change {f : Nat→Tags} (a : Const ρ) (len : atReg ρ .terms N)
    (s : Supplied form h ρ N f) :
    ∃z,Fees h ρ form.op z (4+N*form.rate) ∧ UpTo h z N ∧ Data z N f:=by
  have aux (k : Nat) (l : k≤N) : ∃z d, Steps h ρ .inner form.cycle k z d ∧
      d≤1+k*form.rate ∧ UpTo h z k ∧ Data z k f := by
    induction k with
    | zero => exact ⟨_,_,.start,by omega,⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩,fun _ m=>by omega⟩
    | succ k ih =>
      obtain ⟨y,d,r,b,p,v⟩:=ih (by omega)
      have c : Const (bind ρ .inner k):=⟨a.one,a.neg,a.space⟩
      have sk:=len.small.down (show k≤N by omega)
      obtain ⟨q,run,lim⟩:=step c (one_bound sk) y _ (s k l y p)
      have new:=written c sk y (f k)
      refine ⟨_,_,.step r sk run,by rw [Nat.succ_mul];omega,
        (((p.incl (Nat.le_succ _)).put (j:=15) (by decide) (by decide) _).put (j:=17)
          (by decide) (by decide) _).put (j:=16) (by decide) (by decide) _,?_⟩
      intro i mi
      by_cases e : i=k
      · subst i;exact new.1
      exact new.2 i (by omega) _ (v i (by omega))
  obtain ⟨z,d,r,l,k,f⟩:=aux N (Nat.le_refl _)
  exact ⟨_,⟨_,.loop (var_read len) r,by omega⟩,k,f⟩

#print axioms change
end Tint
end WordRAM.Native.Low32.Chrono
