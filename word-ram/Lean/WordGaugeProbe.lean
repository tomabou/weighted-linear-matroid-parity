import WordGaugeShift
import WordGaugeNorm
/-! A sparse local probe on *two* original low words. A route digit
needs only two consecutive source digits, not all lower support; the
lower-digit carry is uniquely determined from the previous difference.
The low words need not themselves be no-carry representations. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes)
open ParityBud ParityRoute
open WordRelative.Source WordRelative
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow lowCode pad)
variable {w₀ : Books P} {n : Nat} {f g : Nat→Int} {V : Lex P}

def prior (g : Nat→Int) : Nat→Int
  | 0=>0
  | i+1=>(g i+16)/32

def localDigit (g : Nat→Int) (i : Nat) := balanced (g i+prior g i)

def Within (n : Nat) (g : Nat→Int) (r : Int) :=
  ∀i<n,-r≤g i ∧ g i≤r

theorem extract (sh : Shadow sc n V g) (lim : Within n g 32)
    (tag : Tagged sc (List.range n) V f) (small : Within n f 14) :
    ∀i<n,localDigit g i=f i := by
  obtain ⟨t,enc,q,q₀,rec₁⟩:=sh
  obtain ⟨r,r₀,rec₂⟩:=lowCode n f
  have eq:=ParityPriceDigits.inject sc _ _ (Eq.trans (Eq.symm enc) tag)
  let c:=fun i=>r i-q i
  have step (i : Nat) (li : i<n) : g i+c i=f i+32*c (i+1) := by
    have eg:=rec₁ i (Nat.le_of_lt li)
    have ef:=rec₂ i (Nat.le_of_lt li)
    rw [pad,ite_eq_left li] at ef
    dsimp only [c];omega
  have points : ∀i≤n,prior g i=c i ∧ -1≤c i ∧ c i≤1 := by
    intro i
    induction i with
    | zero=>intro;unfold c;rw [prior];omega
    | succ i ih=>
      intro l
      obtain ⟨_,u,v⟩:=ih (by omega)
      have e:=step i l
      have b:=small i l
      have d:=lim i l
      rw [prior];omega
  intro i mi
  have e:=step i mi
  have l:=small i mi
  unfold localDigit balanced
  rw [(points _ (Nat.le_of_lt mi)).1,e]
  omega

def difference (w : Books P) (buf : Nat→Nat→Int) (k i l : Nat) :=
  buf i l-buf (tip w k) l

def probe (w : Books P) (buf : Nat→Nat→Int) (k i l : Nat) :=
  localDigit (difference w buf k i) l

structure LowBank (sc : Scalars P) (n : Nat) (w : Books P) (buf : Nat→Nat→Int) : Prop where
  mem : ∀k∈w.cs,∀i,w.sets k i=true → Shadow sc n (H w i) (buf i) ∧ Within n (buf i) 16

variable {buf : Nat→Nat→Int}
theorem LowBank.read (l : LowBank sc n w buf) (a : Docket w)
    (mk : k∈w.cs) (on : w.sets k i=true)
    (tag : Tagged sc (List.range n) (relPrice w k i) f) (small : Within n f 14) :
    ∀j<n,probe w buf k i j=f j := by
  obtain ⟨lhs,bd⟩:=l.mem _ mk _ on
  obtain ⟨rhs,bt⟩:=l.mem _ mk _ (a.both mk).1
  refine extract (lhs.minus rhs) ?_ tag small
  intro j m
  have p:=bd j m
  have q:=bt j m
  unfold difference
  omega

theorem LowBank.get (l : LowBank sc (grand u) z.book buf)
    (a₀ : Ready sc u z) (a : Ready sc u x) (h : Stable z.book x)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    (i,x.line.desk.s.g.h i)∈centers x ∨
    ∃k∈z.book.cs,z.book.sets k i=true ∧
      (z.book.stalk k,x.book.p (z.book.stalk k))∈centers x ∧
      x.line.desk.s.g.h i=translated z.book x k i ∧
      Tagged sc (List.range (grand u)) (relPrice z.book k i) (probe z.book buf k i) ∧
      ∀j<grand u,probe z.book buf k i j≠0 → z.book.sets k (2*j)=true ∧
        probe z.book buf k i j=2*ForestLine.coeff x.line.desk.shelf.B j := by
  rcases actual a₀ a h mi idle with hit|⟨k,mk,on,price,hold,f,tag,small⟩
  · exact .inl hit
  right
  have dk:=Slice.docket a₀.state.mounted.st a₀.state.mounted.stock.cab
  have read:=l.read dk mk on tag (by
    intro j _
    by_cases e : f j=0
    · omega
    rw [(small j e).2.2,ForestLine.coeff,ParityGrowth.sign]
    split <;> decide)
  refine ⟨k,mk,on,price,hold,?_,?_⟩
  · rw [Tagged,show code (probe z.book buf k i) (List.range (grand u))=code f
        (List.range (grand u)) from ParityNest.code_eq (fun j mj=>read j (List.mem_range.mp mj))]
    exact tag
  intro j mj
  rw [read j mj]
  exact fun e=>(small j e).2


theorem oneSender (a : Ready sc u x)
    (mi : x.line.desk.s.g.role i=.plus) (mj : x.line.desk.s.g.role j=.plus)
    (same : (x.line.desk.s.g.h i).aux=(x.line.desk.s.g.h j).aux) : i=j := by
  have v:=a.state.mounted.st.armed.ready.live
  exact congrArg Subtype.val (ForestSidon.injective v.book.tree.model
    ((v.book.tree.data v.book.equation).singleAux (a:=⟨i,mi⟩) (b:=⟨j,mj⟩) same))

#print axioms oneSender
#print axioms extract
#print axioms LowBank.get
end WordOrbit.Raw
