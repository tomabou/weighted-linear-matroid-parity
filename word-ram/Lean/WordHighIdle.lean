import WordHighOffset
import WordGaugePersist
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

variable {tag center : Nat→Nat} {left right name : Nat→Nat}
structure Assembled (sc:Scalars P) (u:Input F P) (initial x:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m base:Nat) (tag center:Nat→Nat) : Prop where
  fixed:Bank sc u initial V M dec m base
  raw:∀d∈axes x,WordOrbit.raw x.line d=.idle →
    Label sc (Ground u) V M dec m (tag d) (x.book.p d)
  group:∀d∈axes x,WordOrbit.raw x.line d=.idle →
    ∀k∈initial.book.cs,initial.book.stalk k=d →
    Offset sc u initial buf V M dec m (center d) d (x.book.p d)

def addressPair (x:Sheet F P) (base:Nat) (tag center:Nat→Nat) (i:Nat):=
  if i=boss x i then (0,tag i) else (base+i,center (boss x i))

theorem Assembled.live (s:Assembled sc u initial x buf V M dec m base tag center)
    (a:Ready sc u initial) (en:Enabled T sc u x) (stable:Stable initial.book x)
    (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (mi:i∈axes x) (idle:role x i=.idle):
    let p:=addressPair x base tag center i
    p.1<m ∧ p.2<m:=by
  dsimp only [addressPair]
  obtain ⟨_,dm,di,_⟩:=WordOrbit.Raw.Affine.center en.reached.authorized.1 mi idle
  have p:= (WordOrbit.Raw.rest en.reached.authorized.1 dm di).1
  split
  · next eq=>rw [eq];exact ⟨s.fixed.zero.live,(s.raw _ dm p).live⟩
  next ne=>
    obtain ⟨k,mk,eq,h,_⟩:=s.fixed.reachable a en stable bank cover mi idle ne
    exact ⟨h,(s.group _ dm p _ mk eq).active⟩

theorem Assembled.idleRows (s:Assembled sc u initial x buf V M dec m base tag center)
    (a:Ready sc u initial) (en:Enabled T sc u x) (stable:Stable initial.book x)
    (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (installed:∀i∈axes x,role x i=.idle→0<name i ∧ name i<N ∧
      (left (name i),right (name i))=addressPair x base tag center i):
    Virtual.IdleRows sc u initial x buf V M left right name N dec:=by
  constructor
  intro i mi idle
  obtain ⟨lo,hi,addr⟩:=installed i mi idle
  obtain ⟨_,dm,di,pay⟩:=WordOrbit.Raw.Affine.center en.reached.authorized.1 mi idle
  have p:= (WordOrbit.Raw.rest en.reached.authorized.1 dm di).1
  have ti:=WordRelative.Signed.exposed en.big en.even en.legal en.reached dm di
  rw [pay] at ti
  refine ⟨lo,hi,?_⟩
  by_cases ne:i=boss x i
  · simp only [addressPair,ite_eq_left ne,Prod.mk.injEq] at addr
    obtain ⟨u₁,u₂⟩:=addr
    have pp:=s.raw _ dm p
    obtain ⟨y,main,yy,bb⟩:=(Row.mk pp.toResident ti).physical (by decide) cover
    obtain ⟨z,zz⟩:=zeroRow s.fixed.zero cover
    have n:WordOrbit.Raw.Affine.active x i=false:=decide_eq_false (fun h=>h ne)
    have z₁:Virtual.basic initial i (boss x i)=0:=by
      rw [Virtual.basic,WordOrbit.Raw.Affine.firstPrice,ite_eq_left ne];grind
    have z₂:Virtual.offset initial x i=x.book.p (boss x i):=by
      simp only [Virtual.offset,n,WordOrbit.Raw.Affine.secondPrice,WordOrbit.Raw.Affine.key,
        Bool.false_eq_true,ite_false];grind
    have z₃:Virtual.originRow initial buf (grand u) i (boss x i)=(fun _=>0):=by
      funext l;simp only [Virtual.originRow,WordOrbit.Raw.Affine.firstDigit,ite_eq_left ne,Int.neg_zero]
    have z₄:Virtual.biasRow initial x buf (grand u) i y=y:=by
      funext l;simp [Virtual.biasRow,n,WordOrbit.Raw.Affine.secondDigit]
    rw [z₁,z₂,z₃,u₁,u₂,congrArg tag ne]
    exact ⟨z.main,pp.main,zz,y,main.aux,bb,by rw [z₄];exact yy⟩
  obtain ⟨k,mk,id,_,price,value⟩:=s.fixed.reachable a en stable bank cover mi idle ne
  have off:=s.group _ dm p _ mk id
  simp only [addressPair,ite_eq_right ne,Prod.mk.injEq] at addr
  have n:WordOrbit.Raw.Affine.active x i=true:=decide_eq_true ne
  have z₁:Virtual.basic initial i (boss x i)=charge initial i:=by
    rw [Virtual.basic,WordOrbit.Raw.Affine.firstPrice,ite_eq_right ne];grind
  have z₂:Virtual.offset initial x i=centerValue initial (boss x i) (x.book.p (boss x i)):=by
    simp [Virtual.offset,n,WordOrbit.Raw.Affine.secondPrice,WordOrbit.Raw.Affine.key,centerValue]
  have z₃:Virtual.originRow initial buf (grand u) i (boss x i)=commonRow initial buf (grand u) i:=by
    funext l;simp only [Virtual.originRow,WordOrbit.Raw.Affine.firstDigit,ite_eq_right ne,Int.neg_neg]
  have z₄:∀y,Virtual.biasRow initial x buf (grand u) i y=joinedRow initial buf (grand u) (boss x i) y:=by
    intro y;funext l;simp [Virtual.biasRow,n,WordOrbit.Raw.Affine.secondDigit,joinedRow]
  rw [z₁,z₂,z₃,addr.1,addr.2]
  simp only [z₄]
  exact ⟨price.main,off.main,value,off.data⟩

#print axioms Assembled.live
#print axioms Assembled.idleRows
end WordRAM.Native.Centers
