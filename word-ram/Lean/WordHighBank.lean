import WordHighStartup
import WordAliasBook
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

open WordOrbit.Raw (LowBank Stable atMark fixedMask stalkUnique)
open WordOrbit.Raw.Affine (oldTip oldTip_exact commonRow small interior boss)
open WordClockMin (role hgt)
open WordAudit.Anchor (extract_center)
variable {buf : Nat→Nat→Int} {α β γ : Nat→Int} {initial : Sheet F P}
  {V' : Store} {M' : Nat→Int} {d : Nat}


def shadow (h : Mem b) (i:Nat) := get h .gram 0 (get h .gram 1 (dir i) 0).toNat

theorem ghost {h:Mem b} (a:Ready sc u initial)
    (p:Low32.Flat.Balanced.Exact sc h initial (grand u) r) :
    LowBank sc (grand u) initial.book (shadow h):=by
  constructor
  intro j hj i hi
  have live:=a.state.mounted.st.escrow.loc.scope j hj i hi
  obtain ⟨q,_,val,bound⟩:=p.axis _ live
  refine ⟨p.row i live,?_⟩
  intro l lt
  unfold shadow
  rw [val,Int.toNat_natCast]
  have:=bound l lt;omega

structure Bank (sc:Scalars P) (u:Input F P) (z:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m base:Nat) : Prop where
  zero:Resident sc (Ground u) V M dec m 0 0
  anchor:∀i∈axes z,Label sc (Ground u) V M dec m (base+i) (axisPrice z.book i)

theorem Catalog.bank (a:Catalog sc u initial V M dec base start (axes initial).length)
    (dense:∀i,i∈axes initial→i<(axes initial).length):
    Bank sc u initial V M dec (start+initial.book.cs.length+(axes initial).length)
      (start+initial.book.cs.length):=
  ⟨a.stock.zero.data,fun i mi=>a.anchor _ (dense i mi)⟩

theorem Bank.keep (s:Bank sc u initial V M dec m base)
    (e:Intact V M m V' M') (le:m≤n) :
    Bank sc u initial V' M' dec n base :=
  ⟨e.live le s.zero,fun _ hi=>e.label le (s.anchor _ hi)⟩

theorem Bank.anchored (s:Bank sc u initial V M dec m base)
    (a:Ready sc u initial) (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (mk:k∈initial.book.cs) (on:initial.book.sets k i=true) (val:Tight sc u initial.book k i) :
    (base+i<m) ∧ Piece sc (Ground u) (charge initial i) (M (base+i))
      (commonRow initial buf (grand u) i) ∧
      V (base+i)=fill dec (commonRow initial buf (grand u) i) := by
  have hi:=a.state.mounted.st.escrow.loc.scope k mk i on
  have lab:=s.anchor i hi
  have hit:initial.book.cs.any (fun j=>initial.book.sets j i)=true:=
    List.any_eq_true.mpr ⟨k,mk,on⟩
  rw [axisPrice,ite_eq_left hit] at lab
  obtain ⟨l,ml,ab,ro⟩:=Gauge.Word.common (dk a).shape mk
  have read:=(extract_center bank a ml (ab _ on) (ro _ on) (ascend a mk val ml ab)).1
  have t:Tagged sc (Ground u) (charge initial i) (commonRow initial buf (grand u) i):=by
    rw [charge,ro i on]
    unfold commonRow
    simp only [Int.two_mul]
    exact WordRelative.joined read read
  exact ⟨lab.live,⟨t,lab.main⟩,lab.toResident.exactAux ⟨t,fun l=>by have:=small initial buf (grand u) i l;omega⟩
    (fun c l e=>List.mem_range.mpr (cover c l e))⟩

theorem Bank.reachable (s:Bank sc u initial V M dec m base)
    (a:Ready sc u initial) (en:Enabled T sc u x) (stable:Stable initial.book x)
    (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (mi:i∈axes x) (idle:role x i=.idle) (ne:i≠boss x i) :
    ∃k∈initial.book.cs,initial.book.stalk k=boss x i ∧ (base+i<m) ∧
      Piece sc (Ground u) (charge initial i) (M (base+i)) (commonRow initial buf (grand u) i) ∧
      V (base+i)=fill dec (commonRow initial buf (grand u) i) := by
  have own:x.line.mark (x.line.desk.s.g.block i)=some (boss x i):=by
    unfold boss at *
    cases eq:x.line.mark (x.line.desk.s.g.block i) with
    | none=>simp [eq] at ne
    | some d=>rfl
  have rd:=en.reached.authorized.1
  obtain ⟨k,mk,eq,group⟩:=atMark rd stable mi idle own
  obtain ⟨on,fee⟩:=group i mi rfl ne idle
  obtain ⟨j,mj,id,scope⟩:=fixedMask rd stable.1 mi idle own
  have same:=stalkUnique a mk mj (eq.trans id.symm)
  subst j
  exact ⟨k,mk,eq,s.anchored a bank cover mk on (interior rd mi idle own ne fee scope)⟩

#print axioms ghost
#print axioms Bank.reachable
end WordRAM.Native.Centers
