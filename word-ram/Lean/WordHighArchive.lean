import WordHighIdle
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

open WordOrbit.Packed (Dense)
open PortController (span)
open Low32.Flat (Index key)
variable {h g y:Mem b} {ρ:Env b}

def pointed (h:Mem b) (j k v:Nat):=put h .gram 13 j k v
structure Frame (h g:Mem b):Prop where
  rows:∀p,Small b p→∀j,Small b j→∀k,Small b k→
    p≠13 ∨ (k≠4 ∧ (j≠0 ∨ k≠3))→ get g .gram p j k=get h .gram p j k
  matrix:∀p,Small b p→p≠13→∀j k,get g .gram p j k=get h .gram p j k
  other:∀a,a≠.gram→g a=h a

theorem Frame.refl (h:Mem b):Frame h h:=⟨fun _ _ _ _ _ _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.trans (s:Frame h g) (t:Frame g y):Frame h y:=
  ⟨fun p a i b j c n=>(t.rows p a i b j c n).trans (s.rows p a i b j c n),
   fun p a n i j=>(t.matrix p a n i j).trans (s.matrix p a n i j),
   fun _ e=>(t.other _ e).trans (s.other _ e)⟩
theorem edit (h:Mem b) (j k v:Nat) (ok:k=4 ∨ (k=3 ∧ j=0)):Frame h (pointed h j k v):=by
  refine ⟨?_,?_,?_⟩
  · intro p sp i si d sd neq
    simp [get,pointed,put,idx_eq sp,idx_eq si,idx_eq sd]
    grind only
  · intro p sp ne i d;simp [get,pointed,put,idx_eq sp,ne]
  intro a ne;funext x y z;simp [pointed,put,ne]

theorem Frame.index (f:Frame h g) (p:Index h x.book (axes x) dir N)
    (sm:Small b 66):Index g x.book (axes x) dir N:=
  ⟨p.dim,fun _ lt=>(f.matrix 2 (sm.down (by decide)) (by decide) _ _).trans (p.lhs _ lt),
   fun _ lt=>(f.matrix 2 (sm.down (by decide)) (by decide) _ _).trans (p.rhs _ lt),
   fun _ lt=>(f.matrix 2 (sm.down (by decide)) (by decide) _ _).trans (p.tipAt _ lt),
   fun _ lt=>(f.matrix 3 (sm.down (by decide)) (by decide) _ _).trans (p.ptr _ lt),
   fun _ lt _ mi=>(f.matrix 4 (sm.down (by decide)) (by decide) _ _).trans (p.mask _ lt _ mi)⟩

def baseExpr:=Expr.add (.reg .hit) (.mul (.reg .scale) (.reg .inner))
def cutsExpr:=Expr.add baseExpr (.mul (.reg .scale) (.reg .seen))
def tipExpr:=Expr.add baseExpr (.add (ptr 2) (.reg .scale))
def stamp:=Cmd.store .gram (lit 13) budPtr (lit 4) tipExpr
def clear:=Cmd.store .gram (lit 13) (.reg .old) (lit 4) .zero
def archive:=Cmd.both (.store .gram (lit 13) .zero (lit 3) baseExpr)
  (.both (.loop .old (.reg .outer) clear) (.loop .old cutsExpr stamp))

structure Counters (ρ:Env b) (start C t N:Nat):Prop extends Const ρ where
  beginAt:atReg ρ .seen start
  stop:atReg ρ .hit (start+C+t:Nat)
  num:atReg ρ .inner t
  bound:atReg ρ .outer N

theorem Counters.lift (cfg:Counters ρ start k t N) (n:Nat):Counters (bind ρ .old n) start k t N:=
  ⟨⟨cfg.one,cfg.neg,cfg.space⟩,cfg.beginAt,cfg.stop,cfg.num,cfg.bound⟩

theorem Counters.baseRead (cfg:Counters ρ start k t N):
    Eval h ρ baseExpr (start+k:Nat) 5:=by
  have sz:=cfg.stop.small
  have eq:((start+k:Nat):Int)=(start+k+t:Nat)+ -1*(t:Int):=by omega
  rw [eq]
  exact .add (var_read cfg.stop) (.mul (var_read cfg.neg) (var_read cfg.num)
    (sz.down (by omega))) (sz.down (by omega))

theorem Counters.cuts (cfg:Counters ρ start k t N):
    Eval h ρ cutsExpr k 9:=by
  have sz:=cfg.stop.small
  have eq:(k:Int)=(start+k:Nat)+ -1*(start:Int):=by omega
  rw [eq]
  exact .add cfg.baseRead (.mul (var_read cfg.neg) (var_read cfg.beginAt)
    (sz.down (by omega))) (sz.down (by omega))

def writeSlot (h:Mem b) (x:Sheet F P) (base j:Nat):=
  let k:=Low32.Flat.key x.book j
  pointed h (dir (bud x.book k)) 4 (base+tip x.book k)

theorem stampAt (rd:Ready sc u x) (idx:Index h x.book (axes x) dir N)
    (dense:Dense (span u) x.book)
    (cfg:Counters ρ start x.book.cs.length (axes x).length N) (pos:atReg ρ .old j)
    (lt:j<x.book.cs.length) (room:Small b (2*N)):
    Exec h ρ stamp (writeSlot h x (start+x.book.cs.length) j) 89:=by
  let k:=Low32.Flat.key x.book j
  have mk:=key_mem lt
  obtain ⟨left,right⟩:=rd.state.mounted.st.escrow.axes mk
  have tipMem:tip x.book k∈axes x:=by unfold tip;split;exact left;exact right
  have budMem:bud x.book k∈axes x:=by unfold bud;split;exact right;exact left
  have a:=idx.dim _ left
  have b:=idx.dim _ right
  have c:=idx.dim _ tipMem
  have d:=idx.dim _ budMem
  have tx:Eval h ρ (ptr 2) (dir (tip x.book k)) 12:=by
    unfold k;rw [←idx.tipAt _ lt]
    exact .load (cfg.toConst.literal 2 (by decide)) (var_read pos) (cfg.toConst.literal 2 (by decide))
  have fst:Eval h ρ (ptr 0) (dir (x.book.link k).1) 8:=by
    unfold k;rw [←idx.lhs _ lt]
    exact .load (cfg.toConst.literal 2 (by decide)) (var_read pos) zero_read
  have snd:Eval h ρ (.load .gram (lit 2) (.reg .old) (.reg .labels)) (dir (x.book.link k).2) 8:=by
    unfold k;rw [←idx.rhs _ lt]
    exact .load (cfg.toConst.literal 2 (by decide)) (var_read pos) (var_read cfg.one)
  have dest:Eval h ρ budPtr (dir (bud x.book k)) 32:=by
    have val: ↑(dir (x.book.link k).1)+(dir (x.book.link k).2:Int)+(-1:Int)*dir (tip x.book k)=dir (bud x.book k):=by
      unfold tip bud;split <;>omega
    rw [←val]
    exact .add (.add fst snd (room.down (by unfold k;omega)))
      (.mul (var_read cfg.neg) tx (room.down (by omega))) (by rw [val];exact room.down (by omega))
  have small:=WordOrbit.Packed.bound dense rd tipMem
  have hi:=cfg.stop.small
  have src:Eval h ρ tipExpr (start+x.book.cs.length+tip x.book k:Nat) 20:=by
    have eq:((start+x.book.cs.length+tip x.book k:Nat):Int)=
        (start+x.book.cs.length:Nat)+(dir (tip x.book k)+(-1:Int)):=by unfold dir;omega
    rw [eq]
    exact .add cfg.baseRead (.add tx (var_read cfg.neg) (room.down (by unfold dir at *;omega)))
      (by rw [←eq];exact hi.down (by omega))
  exact .store (cfg.toConst.literal 13 (by decide)) dest (cfg.toConst.literal 4 (by decide)) src

#print axioms stampAt
end WordRAM.Native.Centers
