import WordAuditRoots
import WordAuditPositions
import WordAuditHistogram
namespace WordRAM.Native.Low32.Flat.Freeze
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

open Reopen Reopen.Gauge
variable {w : Books P} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}

def ptr (reg:Reg) : Expr := .load .gram three (.reg reg) .zero
def search : Expr :=
  .test (.add (ptr .seen) (.mul (.reg .scale) (.reg .blk)))
    (.add (base .tj) (.reg .seen)) (.reg .hit)
def right : Expr := .fold .seen .hit (.reg .terms) search

def result (x:Sheet F P) (r i k:Nat) :=
  if (axes x).idxOf i<k then physical x r i else 0

theorem physicalAt (nd:(axes x).Nodup) (mt:t<(axes x).length) :
    physical x r (atAxis (axes x) t)=r+2*x.book.cs.length+t:=by
  simp [physical,atAxis,List.getElem?_eq_getElem mt,nd.idxOf_getElem _ mt,addr]

theorem inverse (q:Scene h x dir r) (p:At ρ r x.book.cs.length t)
    (nd:(axes x).Nodup) (mi:i∈axes x) (target:atReg ρ .blk (dir i))
    (row:atReg ρ .terms (axes x).length) (space:Small b (r+steps x.book (axes x)))
    (k:Nat) (le:k≤(axes x).length) :
    ∃ cost,Iter h ρ .seen .hit search k (result x r i k) cost ∧ cost≤1+26*k := by
  unfold steps at space
  have cap:(axes x).idxOf i<(axes x).length:=List.idxOf_lt_length_iff.mpr mi
  induction k with
  | zero=>simp only [result,Nat.not_lt_zero,↓reduceIte];exact ⟨_,.start,by omega⟩
  | succ k ih=>
    obtain ⟨_,prev,cost⟩:=ih (by omega)
    let a:=result x r i k
    have sk:Small b k:=row.small.down (by omega)
    have unit:=p.pass k a
    have idx:atReg (bind2 ρ .seen .hit k a) .seen k:=counter sk (by decide)
    have sa:Small b a:=space.down (by unfold a result physical addr;split <;>omega)
    have fit:=nat_fits sa
    have acc:=var_read (h:=h) (accumulator (ρ:=ρ) (i:=.seen) (j:=.hit) (t:=k) fit)
    let l:=atAxis (axes x) k
    have ml:l∈axes x:=axis_mem le
    have read:Eval h (bind2 ρ .seen .hit k a) (ptr .seen) (dir l) 8:=by
      unfold l;rw [←q.data.ptr _ le];exact .load unit.three (var_read idx) zero_read
    have val:Eval h (bind2 ρ .seen .hit k a) (.add (base .tj) (.reg .seen))
        (r+2*x.book.cs.length+k:Nat) 9:=by
      have z:=unit.base (h:=h) unit.cuts (space.down (by omega))
      simpa using Eval.add z (var_read idx) (by simpa using nat_fits (space.down (show r+2*x.book.cs.length+k≤r+(2*x.book.cs.length+(axes x).length) by omega)))
    have back:atReg (bind2 ρ .seen .hit k a) .blk (dir i):=saved target (by decide) (by decide)
    have size:=q.data.dim _ mi
    have dim:=q.data.dim _ ml
    have diff:Eval h (bind2 ρ .seen .hit k a)
        (.add (ptr .seen) (.mul (.reg .scale) (.reg .blk))) ((dir l:Int)+ -1*dir i) 12:=by
      have sr:Small b r:=p.start.small
      unfold Small at sr
      exact .add read (.mul (var_read unit.neg) (var_read back) (by unfold Fits;omega))
        (by unfold Fits;omega)
    have hit:(axes x).idxOf l=k:=by simp [l,atAxis,List.getElem?_eq_getElem le,nd.idxOf_getElem _ le]
    rw [Nat.mul_succ]
    by_cases eq:dir l=dir i
    · have same:l=i:=q.inj _ ml _ mi eq
      rw [same] at hit
      rw [show (dir l:Int)+ -1*dir i=0 by omega] at diff
      rw [show result x r i (k+1)=r+2*x.book.cs.length+k by simp [result,physical,addr,hit]]
      exact ⟨_,.step prev sk fit (.yes diff val),by omega⟩
    have ne:(axes x).idxOf i≠k:=by
      intro he
      have id:l=i:=by
        unfold l atAxis
        rw [←he,List.getElem?_eq_getElem cap,Option.getD_some,List.getElem_idxOf]
      exact eq (congrArg _ id)
    have same:result x r i (k+1)=a:=by unfold a result;split <;> split <;>omega
    rw [same]
    exact ⟨_,.step prev sk fit (.no diff (by omega) acc),by omega⟩

theorem resolve (q:Scene h x dir r) (p:At ρ r x.book.cs.length t)
    (nd:(axes x).Nodup) (mi:i∈axes x) (target:atReg ρ .blk (dir i))
    (row:atReg ρ .terms (axes x).length) (space:Small b (r+steps x.book (axes x))) :
    ∃ cost,Eval h ρ right (physical x r i) cost ∧ cost≤4+26*(axes x).length:=by
  obtain ⟨_,a,le⟩:=inverse q p nd mi target row space _ (Nat.le_refl _)
  rw [result,ite_eq_left (List.idxOf_lt_length_iff.mpr mi)] at a
  exact ⟨_,.fold (var_read row) a,by omega⟩

def squash (z:Int) := max (-2) (min 2 (z/2))
def trim : Expr := table squash (.reg .hit) (-16) 33

def far (h:Mem b) (x:Sheet F P) (r i d:Nat) :=
  localDigit (diff h (physical x r i) (physical x r (refAxis x.book i))) d

theorem centered (lt:d<n) :
    squash (far h x r i d)=WordAudit.Anchor.centerRow x.book (buffer h x r) n i d := by
  cases find:headOf x.book i x.book.cs with
  | none=>
    have empty:¬∃k∈x.book.cs,x.book.sets k i=true:=by
      rintro ⟨k,mk,on⟩
      exact List.find?_eq_none.mp find k mk on
    rw [WordAudit.Anchor.zero _ _ _ (.inr empty)]
    cases d <;> simp [squash,far,localDigit,WordOrbit.Raw.prior,diff,refAxis,find,balanced] <;> decide
  | some a=>
    have live:x.book.cs.any (fun k=>x.book.sets k i)=true:=
      List.any_eq_true.mpr ⟨a,List.mem_of_find?_eq_some find,List.find?_some (p:=fun k=>x.book.sets k i) find⟩
    have eq:Reopen.Gauge.Word.root x.book i=a:=by
      unfold Reopen.Gauge.Word.root;change (headOf x.book i x.book.cs).getD 0=a
      rw [find];rfl
    rw [WordAudit.Anchor.centerRow,ite_eq_left ⟨lt,live⟩,WordAudit.Anchor.raw,eq,far,refAxis,find]
    rfl

def direct (d:Coord) : Option Nat := some d.1
def line (h:Mem b) (x:Sheet F P) (r n t d:Nat) :=
  WordAudit.Anchor.matrix x (buffer h x r) n direct t (d,0)

theorem line_limit (h:Mem b) (x:Sheet F P) (r n t:Nat) : ParityRoute.small (line h x r n t) := by
  intro d
  have z:=(WordAudit.Anchor.matrix_bounded x (buffer h x r) n direct t (d,0))
  unfold line;omega

theorem line_val (mt:t<(axes x).length) (lt:d<n) :
    squash (far h x r (atAxis (axes x) t) d)=line h x r n t d:=by
  rw [centered lt]
  unfold line WordAudit.Anchor.matrix
  change WordAudit.Anchor.centerRow _ _ _ _ _=(match (axes x)[t]?,direct (d,0) with
    | some i,some l=>WordAudit.Anchor.centerRow x.book (buffer h x r) n i l
    | _,_=>0)
  rw [atAxis,List.getElem?_eq_getElem mt]
  rfl

theorem squash_read (p:Const ρ) (mt:t<(axes x).length) (lt:d<n)
    (read:atReg ρ .hit (far h x r (atAxis (axes x) t) d)) (mem:Mem b) :
    ∃ q,Eval mem ρ trim (line h x r n t d) q ∧ q≤2343 := by
  have bound:∀z,-16≤squash z ∧ squash z≤16:=by intro z;unfold squash;omega
  rw [←line_val mt lt]
  exact p.lookup (var_read read) squash bound (-16) (n:=33)
    (by unfold far localDigit balanced;omega)

#print axioms squash_read
#print axioms resolve
end WordRAM.Native.Low32.Flat.Freeze
