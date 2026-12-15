import WordHighWork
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

open WordRoll.Buckets (ReadyAt Core expression walk nextReg)
open WordBootAuxCPU (jumpAt)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {J:File b} {v:Coord→Int} {args:Terms Nat} {dest:Nat}

open Reentry (Restarted)

theorem fromGram (s:Chart x D.main N) (dir:Bases x D base)
    (eq:E.main .gram=D.main .gram) : Chart x E.main N ∧ Bases x E base:=by
  refine ⟨s.copy ?_,?_⟩
  · intro p _ _ i j;unfold get;rw [eq]
  intro i h;unfold get;rw [eq];exact dir _ h

theorem cutsAt (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u p)
    (s:Stock sc u x V M dec start base start 0)
    (fit:3*maxPrice u p≤K) (cover:WordRoll.Covers dec (grand u))
    (chart:Chart x D.main N) (prices:Bases x D base)
    (reg:Control D start start N 0 x.book.cs.length)
    (tb:TripleTable D V M start r w K)
    (cap:Small b (2*N+2*x.book.cs.length)) (room:RoomFor b 3 1 K w 1 1)
    (sm:Small b (start+x.book.cs.length))
    (front tail:List Code) (pc:Small b (front.length+24)) :
    let n:=x.book.cs.length
    ∃E q V' M',Run C I (front++loopAt true front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+25))) q ∧
      q≤Batch n start r w ∧ TripleTable E V' M' (start+n) r w K ∧
      Control E (start+n) start N n n ∧ E.main .gram=D.main .gram ∧
      Intact V M start V' M' ∧ Stock sc u x V' M' dec (start+n) base start n:=by
  intro n
  refine work (A:=D) (m:=start) (i:=0) front tail true pc room sm
    (fun i V M=>Stock sc u x V M dec (start+i) base start i)
    ?_ tb reg (by omega) rfl s
  intro i lt J eq reg V M h
  obtain ⟨cc,bb⟩:=fromGram chart prices eq
  have fd:=cutFeed en.reached.authorized.1 cc bb reg lt (sm.down (by omega)) cap
  obtain ⟨z,v,rule,live⟩:=cutPlan en wgt h lt fit cover N
  refine ⟨_,z,v,fd,rule,?_⟩
  have prev:Intact V M (start+i) (putAt V (start+i) v) (putAt M (start+i) z):=
    fun _ h=>⟨before _ _ h,before _ _ h⟩
  rw [Nat.add_assoc] at live
  exact h.next en.reached.authorized.1 lt rfl prev live

structure Catalog (sc:Scalars P) (u:Input F P) (x:Sheet F P) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (base start t:Nat) : Prop where
  stock:Stock sc u x V M dec (start+x.book.cs.length+t) base start x.book.cs.length
  anchor:∀i<t,Label sc (Ground u) V M dec (start+x.book.cs.length+t)
    (start+x.book.cs.length+i) (axisPrice x.book i)

theorem bodyAt (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u p)
    (s:Stock sc u x V M dec (start+x.book.cs.length) base start x.book.cs.length)
    (fit:3*maxPrice u p≤K) (cover:WordRoll.Covers dec (grand u))
    (chart:Chart x D.main N) (prices:Bases x D base)
    (dense:∀i,i∈axes x ↔ i<(axes x).length)
    (reg:Control D (start+x.book.cs.length) start N 0 (axes x).length)
    (tb:TripleTable D V M (start+x.book.cs.length) r w K)
    (room:RoomFor b 3 1 K w 1 1) (sm:Small b (start+x.book.cs.length+(axes x).length))
    (front tail:List Code) (pc:Small b (front.length+24)) :
    let n:=(axes x).length
    let u₀:=start+x.book.cs.length
    ∃E q V' M',Run C I (front++loopAt false front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+25))) q ∧
      q≤Batch n u₀ r w ∧ TripleTable E V' M' (u₀+n) r w K ∧
      Control E (u₀+n) start N n n ∧ E.main .gram=D.main .gram ∧
      Intact V M u₀ V' M' ∧ Catalog sc u x V' M' dec base start n:=by
  intro n u₀
  refine work (A:=D) (m:=u₀) (i:=0) front tail false pc room sm
    (fun i V M=>Catalog sc u x V M dec base start i)
    ?_ tb reg (by omega) rfl ⟨s,fun _ h=>by omega⟩
  intro i lt J eq reg V M h
  obtain ⟨cc,bb⟩:=fromGram chart prices eq
  have mi:=(dense _).mpr lt
  have fd:=bodyFeed cc bb reg mi (sm.down (by omega))
  obtain ⟨z,v,rule,live⟩:=bodyPlan en wgt h.stock mi fit cover N
  have prev:Intact V M (u₀+i) (putAt V (u₀+i) v) (putAt M (u₀+i) z):=
    fun _ h=>⟨before _ _ h,before _ _ h⟩
  refine ⟨_,z,v,fd,rule,⟨h.stock.keep prev (Nat.le_succ _),?_⟩⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact prev.label (Nat.le_succ _) (h.anchor j lt)
  exact live

#print axioms cutsAt
#print axioms bodyAt
end WordRAM.Native.Centers
