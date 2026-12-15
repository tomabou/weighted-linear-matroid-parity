import WordHighOperands
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

open WordRoll.Buckets (ReadyAt)
structure Control (D:File b) (m start r i n:Nat) : Prop extends ReadyAt D m i n r where
  beginAt : atReg D.env .seen start

def Bases (x:Sheet F P) (D:File b) (base:Nat) :=
  ∀i∈axes x,get D.main .gram 13 (dir i) 0=↑(base+i)

def ptr (a:Nat) := Expr.load .gram (lit 2) (.reg .old) (lit a)
def budPtr : Expr :=
  .add (.add (ptr 0) (.load .gram (lit 2) (.reg .old) (.reg .labels))) (.mul (.reg .scale) (ptr 2))
def cutParent : Expr :=
  .load .gram (.reg .labels)
    (.add (.reg .outer) (.add (.add (.reg .old) (.reg .old)) (.reg .labels))) .zero
def axis : Expr:= .add (.reg .old) (.reg .labels)
def axisParent : Expr :=
  .load .gram (.reg .labels) (.load .gram (.reg .labels) axis .zero) (.reg .labels)

def requests (a:Bool) := if a then recipe true cutParent budPtr (sourceRow (ptr 2))
  else recipe false axisParent axis .zero

theorem oldRead (reg:Control D m start r t n) (h:Same D E) :
    atReg E.env .old t := (h.env _ (by decide) (by decide)).trans reg.src

theorem cutFeed (rd:Ready sc u x) (c:Chart x D.main r)
    (prices:Bases x D base) (reg:Control D m start r t n)
    (lt:t<x.book.cs.length) (fit:Small b (start+t))
    (cap:Small b (2*r+2*x.book.cs.length)) :
    Feed D (requests true) (cutArgs x.book base start r t) := by
  let k:=Low32.Flat.key x.book t
  have key:=key_mem lt
  obtain ⟨left,right⟩:=rd.state.mounted.st.escrow.axes key
  have tipMem:tip x.book k∈axes x:=by unfold tip;split;exact left;exact right
  have budMem:bud x.book k∈axes x:=by unfold bud;split;exact right;exact left
  have parent:Reads D cutParent (parentKey r x.book t) 10:=by
    intro E h
    have cn:=h.const reg.const
    have baseR:atReg E.env .outer r:=(h.env _ (by decide) (by decide)).trans reg.top
    have eq:get E.main .gram 1 (r+2*t+1) 0=parentKey r x.book t:=by
      unfold get;rw [h.tape];exact (c.ext.roll _ lt).left
    have a:=var_read (h:=E.main) (oldRead reg h)
    have d:=Eval.add a a (cap.down (by omega))
    have q:=Eval.add d (var_read cn.one) (cap.down (by omega))
    have row:=Eval.add (var_read baseR) q (cap.down (by omega))
    rw [show (r:Int)+(↑t+↑t+1)=(r+2*t+1:Nat) by omega] at row
    rw [←eq]
    exact .load (var_read cn.one) row zero_read
  have nth (j z:Nat) (l:j≤2) (g:get D.main .gram 2 t j=z) :
      Reads D (ptr j) z (8+2*j):=by
    intro E h
    have i:get E.main .gram 2 t j=z:=by unfold get;rw [h.tape];exact g
    have cn:=h.const reg.const
    have v:Eval E.main E.env (lit j) j (1+2*j):=by
      simpa only [Int.natAbs_natCast] using cn.literal (h:=E.main) j (by omega)
    rw [←i,show 8+2*j=5+1+(1+2*j)+1 by omega]
    exact .load (cn.literal 2 (by decide)) (var_read (oldRead reg h)) v
  have tx:=nth 2 _ (by decide) (c.idx.tipAt _ lt)
  have budR:Reads D budPtr (dir (bud x.book k)) 32:=by
    intro E h
    have fst:=nth 0 _ (by decide) (c.idx.lhs _ lt) _ h
    have snd:Eval E.main E.env (.load .gram (lit 2) (.reg .old) (.reg .labels))
        (dir (x.book.link (Low32.Flat.key x.book t)).2) 8:=by
      have eq:get E.main .gram 2 t 1=dir (x.book.link (Low32.Flat.key x.book t)).2:=by
        unfold get;rw [h.tape];exact c.idx.rhs _ lt
      rw [←eq]
      exact .load ((h.const reg.const).literal 2 (by decide)) (var_read (oldRead reg h)) (var_read (h.const reg.const).one)
    have x0:=c.idx.dim _ left
    have x1:=c.idx.dim _ right
    have x2:=c.idx.dim _ tipMem
    have x3:=c.idx.dim _ budMem
    have sum:=Eval.add fst snd (cap.down (by omega))
    have neg:=Eval.mul (var_read (h.const reg.const).neg) (tx _ h) (cap.down (by unfold k at x2;omega))
    have val: ↑(dir (x.book.link k).1)+(dir (x.book.link k).2:Int)+(-1:Int)*dir (tip x.book k)=dir (bud x.book k):=by
      unfold tip bud;split <;>omega
    have ans:=Eval.add sum neg (by rw [show k=Low32.Flat.key x.book t from rfl] at val;rw [val];exact nat_fits (cap.down (by unfold k at x3;omega)))
    rw [show k=Low32.Flat.key x.book t from rfl] at val
    rw [val] at ans
    exact ans
  refine operands reg.const reg.top reg.beginAt (Low32.Flat.handle _ _ _ _) fit true parent budR (prices _ budMem) ?_ (by decide)
  intro E h
  have e:get E.main .gram 13 (dir (tip x.book k)) 0=↑(base+tip x.book k):=by
    unfold get;rw [h.tape];exact prices _ tipMem
  change ∃q,Eval E.main E.env _ ↑(base+tip x.book k) q ∧ _
  rw [←e]
  exact ⟨_,.load ((h.const reg.const).literal 13 (by decide)) (tx _ h) zero_read,by decide⟩

theorem bodyFeed (c:Chart x D.main r) (prices:Bases x D base)
    (reg:Control D m start r i n) (mi:i∈axes x) (fit:Small b (start+x.book.cs.length)) :
    Feed D (requests false) (bodyArgs x.book base start r i) := by
  have atI:Reads D axis (dir i) 3:=by
    intro E h
    have sz:=reg.top.small.down (Nat.le_of_lt (c.idx.dim _ mi))
    rw [dir,Int.natCast_add]
    exact .add (var_read (oldRead reg h)) (var_read (h.const reg.const).one) (nat_fits sz)
  have pr:Reads D axisParent (top r x.book i x.book.cs.length) 9:=by
    intro E h
    obtain ⟨j,lt,eq⟩:=List.mem_iff_getElem.mp mi
    have idx:atAxis (axes x) j=i:=by simp [atAxis,List.getElem?_eq_getElem lt,eq]
    have col:=c.ext.rev j lt
    have u:=(c.ext.leaf j lt).right
    rw [idx] at col u
    have read:get E.main .gram 1 (dir i) 0=Low32.Flat.addr x.book r j:=by
      unfold get;rw [h.tape];exact col
    have val:get E.main .gram 1 (Low32.Flat.addr x.book r j) 1=top r x.book i x.book.cs.length:=by
      unfold get;rw [h.tape];exact u
    have one:=var_read (h:=E.main) (h.const reg.const).one
    have arg:=Eval.load (a:=.gram) one (atI _ h) zero_read
    rw [read] at arg
    rw [←val]
    exact .load one arg one
  exact operands reg.const reg.top reg.beginAt (Low32.Flat.handle _ _ _ _) fit false pr atI (prices _ mi)
    (fun _ _=>⟨_,.zero,by decide⟩) (by decide)

#print axioms cutFeed
#print axioms bodyFeed
end WordRAM.Native.Centers
