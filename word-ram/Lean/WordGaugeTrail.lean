import WordGaugeReset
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

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}


structure Map (h : Mem b) (q : Tiles) (f : Nat→Nat) (xs : Legs) (p : Nat) : Prop where
  data : ∀i j,(i,j)∈xs→
    get h .gram 8 0 i=f i+1 ∧ get h .gram 8 9 i=j
  next : ∀i j,(i,j)∈xs→j≠p→get h .gram 8 10 j=q.mate j

def ptr := Double.read 11 .zero
def prev := Double.read 11 (.reg .labels)
def far := Double.read 9 ptr
def found := Expr.add far (.mul (.reg .scale) (.reg .width))
def mate := Double.read 10 far
def behind := Expr.add prev (.mul .zero (Double.read 7 .zero))
def there := Expr.add ptr (.mul .zero (.add (lit 30) (lit 5)))
def nextParent := Expr.test found behind far
def nextAxis := Expr.test found there mate

def back (j r p : Nat) := if j=p then r else j
def forward (q : Tiles) (i j p : Nat) := if j=p then i else q.mate j
def Slot (h : Mem b) (i r : Nat) := get h .gram 8 11 0=i ∧ get h .gram 8 11 1=r

theorem Map.shift {k : Nat} (m : Map h q₀ f xs p) (fr : Frame h out 8 k) (a : Small b 11)
    (ne : k=4 ∨ k=11) : Map out q₀ f xs p :=
  ⟨fun i j e=>⟨(fr.gr _ (a.down (by decide)) _ small_zero (.inr (by omega)) _).trans (m.data i j e).1,
    (fr.gr _ (a.down (by decide)) _ (a.down (by decide)) (.inr (by omega)) _).trans (m.data i j e).2⟩,
    fun i j e n=>(fr.gr _ (a.down (by decide)) _ (a.down (by decide)) (.inr (by omega)) _).trans (m.next i j e n)⟩

theorem refs (a : Const ρ) (s : Slot h i r) :
    Eval h ρ ptr i 42 ∧ Eval h ρ prev r 42 ∧ Small b i ∧ Small b r := by
  obtain ⟨l,si⟩:=Double.load a (by decide) (i:=0) zero_read s.1
  obtain ⟨w,sr⟩:=Double.load a (by decide) (i:=1) (var_read a.one) s.2
  exact ⟨l,w,si,sr⟩

theorem seek (a : Const ρ) (end_ : atReg ρ .width p)
    (m : Map h q₀ f xs p) (mi : (i,j)∈xs) (s : Slot h i r) :
    Eval h ρ nextParent (back j r p) 163 ∧ Eval h ρ nextAxis (forward q₀ i j p) 202 ∧
    Small b (back j r p) ∧ Small b (forward q₀ i j p) := by
  obtain ⟨x,y,si,sr⟩:=refs a s
  obtain ⟨z,sj⟩:=Double.load a (by decide) x (m.data i j mi).2
  have sp:=end_.small
  have nf : Fits b (-1*(p:Int)):=by unfold Small at sp;unfold Fits;omega
  have df : Fits b ((j:Int)+ -1*(p:Int)):=by unfold Small at sj sp;unfold Fits;omega
  have cmp:=Eval.add z (.mul (var_read a.neg) (var_read end_) nf) df
  unfold forward back
  split
  next eq=>
    rw [show (j:Int)+ -1*(p:Int)=0 by omega] at cmp
    have zero₀:=Eval.mul (h:=h) (ρ:=ρ) .zero (Eval.load (a:=.gram) (a.literal (8:Nat) (by decide))
      (a.literal (7:Nat) (by decide)) (show Eval h ρ .zero (0:Nat) 1 from zero_read)) (by rw [Int.zero_mul];exact fits_zero)
    have void:=Eval.add (a.literal (h:=h) (30:Nat) (by decide)) (a.literal (5:Nat) (by decide)) 
      (show Fits b ((30:Nat)+(5:Nat):Int) from a.fits (by decide))
    have zero₁:=Eval.mul (h:=h) (ρ:=ρ) .zero void (by rw [Int.zero_mul];exact fits_zero)
    rw [Int.zero_mul] at zero₀ zero₁
    have b₀:=Eval.add y zero₀ (by rw [Int.add_zero];exact nat_fits sr)
    have b₁:=Eval.add x zero₁ (by rw [Int.add_zero];exact nat_fits si)
    rw [Int.add_zero] at b₀ b₁
    exact ⟨.yes cmp b₀,.yes cmp b₁,sr,si⟩
  next ne=>
    obtain ⟨e,sm⟩:=Double.load a (by decide) z (m.next i j mi ne)
    exact ⟨.no cmp (by omega) z,.no cmp (by omega) e,sj,sm⟩
#print axioms seek
end Trail
end WordRAM.Native.Low32.Chrono
