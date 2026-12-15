import WordFieldReturnMask
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}


def offset (col:Bool):Expr:=if col then .reg .blk else .zero
def position (col:Bool):Expr:=.add (offset col) (.reg .outer)
def handle (col:Bool):Expr:=.add (.load .gram (lit 3) (position col) .zero) (.reg .scale)
def signal (col:Bool):Expr:=if col then .reg .labels else .zero

def stamp (col:Bool):Cmd:=
 .both (.store .gram (lit 8) (lit 12) (position col) (handle col))
   (.both (.store .gram (lit 8) (lit 13) (handle col) (position col))
    (.store .gram (lit 8) (lit 14) (handle col) (signal col)))

theorem stage (cn:Const ρ) (si:atReg ρ .outer i)
    (base:∀v:Mem b,Eval v ρ (offset flag) o 1)
    (sideAt:∀v:Mem b,Eval v ρ (signal flag) (side x.line j) 1)
    (num:initial x j=o+i) (p:Flat.Index old x.book (axes x) dir r)
    (pt:atAxis (axes x) (o+i)=j) (lim:o+i<(axes x).length)
    (sp:Small b (axes x).length) (f:Pad old h):
    Exec h ρ (stamp flag) (table h x.line (initial x) j) 184:=by
  have pos (v:Mem b) : Eval v ρ (position flag) (initial x j) 3:=by
    rw [num,Int.natCast_add]
    exact .add (base v) (var_read si) (by rw [←Int.natCast_add];exact nat_fits (sp.down (by omega)))
  have arg (v:Mem b) (e:Pad old v) : Eval v ρ (handle flag) j 14:=by
    have lookup:=Eval.load (a:=.gram) (cn.literal 3 (by decide)) (pos v) zero_read
    rw [num,e.gr _ (cn.space.down (by decide)) _ (sp.down (by omega)) (.inl (by decide)),p.ptr _ lim,pt] at lookup
    have h:Fits b (dir j):=by rw [←pt,←p.ptr _ lim];exact Subtype.property _
    have z:=Eval.add lookup (var_read cn.neg) (by unfold dir Fits at h ⊢;omega)
    rw [show (dir j:Int)+ -1=j by unfold dir;omega] at z
    exact z
  have s₁ := f.put (initial x j) (j:Int) (j:=12) (by decide) (by decide)
  have s₂ := s₁.put j (initial x j:Int) (j:=13) (by decide) (by decide)
  exact .both (.store (cn.literal _ (by decide)) (cn.literal _ (by decide)) (pos h) (arg h f))
    (.both (.store (cn.literal _ (by decide)) (cn.literal _ (by decide)) (arg _ s₁) (pos _))
      (.store (cn.literal _ (by decide)) (cn.literal _ (by decide)) (arg _ s₂) (sideAt _)))

def Tagged (h:Mem b) (x:Sheet F P) (n:Nat):=
  ∀j∈axes x,initial x j<n→Decode.Data h x.line (initial x) j

theorem scan (cn:Const ρ) (num:atReg ρ R n)
    (base:∀i:Nat,∀v:Mem b,Eval v (bind ρ .outer i) (offset flag) o 1)
    (sign:∀i:Nat,i<n→∀v:Mem b,Eval v (bind ρ .outer i) (signal flag)
      (side x.line (atAxis (axes x) (o+i))) 1)
    (p:Flat.Index old x.book (axes x) dir r)
    (nd:(axes x).Nodup) (sz:Small b r)
    (lim:o+n≤(axes x).length) (sp:Small b (axes x).length)
    (f:Pad old h) (t:Tagged h x o):
    ∃y,Exec h ρ (.loop .outer (.reg R) (stamp flag)) y (4+n*187) ∧
      Pad old y ∧ Tagged y x (o+n):=by
  apply GaugeClass.loop num (fun i y=>Pad old y ∧ Tagged y x (o+i)) ⟨f,by simpa using t⟩
  intro i mi v vf
  let j:=atAxis (axes x) (o+i)
  have l:o+i<(axes x).length:=by omega
  have jm:j∈axes x:=by simp only [j,atAxis,List.getElem?_eq_getElem l,Option.getD_some];exact List.getElem_mem ..
  have ind:initial x j=o+i:=by simp [WordOrbit.Address.initial,j,atAxis,List.getElem?_eq_getElem l,nd.idxOf_getElem _ l]
  have s:atReg (bind ρ .outer i) .outer i:=one_bound (num.small.down (by omega))
  have d:Const (bind ρ .outer i):=⟨cn.one,cn.neg,cn.space⟩
  have h:=stage d s (base i) (sign _ mi) ind p rfl l sp vf.1
  obtain ⟨f',fresh,keep⟩:=Decode.fresh (name:=initial x) cn.space
    (show Small b j from sz.down (by have:=p.dim _ jm;unfold dir at this;omega))
    (sp.down (by omega)) vf.1 x.line
  refine ⟨_,h,f',?_⟩
  intro k mk small
  by_cases lt:initial x k<o+i
  · have ne:initial x k≠initial x j:=by omega
    exact keep k (fun e=>ne (congrArg _ e)) ne
      (sz.down (by have:=p.dim _ mk;unfold dir at this;omega)) (sp.down (by omega)) (vf.2 _ mk lt)
  have nm:initial x k=o+i:=by omega
  have eq:atAxis (axes x) (initial x k)=k:=by
    have l:initial x k<(axes x).length:=by omega
    rw [atAxis,List.getElem?_eq_getElem l,Option.getD_some]
    exact List.getElem_idxOf l
  rw [nm] at eq
  rw [←eq]
  exact fresh


def names := Cmd.both (.loop .outer (.reg .blk) (stamp false)) (.loop .outer (.reg .ti) (stamp true))

theorem install (cn:Const ρ) (rows:atReg ρ .blk x.line.desk.shelf.rows.length)
    (cols:atReg ρ .ti x.line.desk.shelf.cols.length)
    (p:Flat.Index h x.book (axes x) dir r) (nd:(axes x).Nodup) (sz:Small b r)
    (sp:Small b (axes x).length):
    ∃y,Exec h ρ names y (8+187*(axes x).length) ∧
      Pad h y ∧ ∀j∈axes x,Decode.Data y x.line (initial x) j:=by
  let g:=x.line.desk.shelf
  have eh:axes x=g.rows++g.cols:=rfl
  have le:(axes x).length=g.rows.length+g.cols.length:=by rw [eh,List.length_append]
  have rd (i:Nat) (l:i<g.rows.length):atAxis (axes x) (0+i)∈x.line.desk.shelf.rows:=by
    rw [atAxis,eh,Nat.zero_add,List.getElem?_append_left l,List.getElem?_eq_getElem l,Option.getD_some]
    exact List.getElem_mem ..
  have cd (i:Nat) (l:i<g.cols.length):atAxis (axes x) (g.rows.length+i)∉x.line.desk.shelf.rows:=by
    rw [atAxis,eh,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem l,Option.getD_some]
    rw [eh] at nd
    exact fun a=>(List.nodup_append.mp nd).2.2 _ a _ (List.getElem_mem ..) rfl
  have zero:Pad h h:=⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨y,e,f,t⟩:=scan (o:=0) (flag:=false) cn rows (fun _ _=>.zero)
    (fun i l _=>by rw [side,ite_eq_left (rd i l)];exact .zero)
    p nd sz (by rw [Nat.zero_add];exact Nat.le.intro le.symm) sp zero (fun _ _ hi=>by omega)
  rw [Nat.zero_add] at t
  obtain ⟨z,e',f',t'⟩:=scan (o:=g.rows.length) (flag:=true) cn cols (fun _ _=>var_read (show atReg (bind ρ .outer _) .blk g.rows.length from rows))
    (fun i l _=>by rw [side,ite_eq_right (cd i l)];exact var_read (show atReg (bind ρ .outer i) .labels 1 from cn.one))
    p nd sz (Nat.le_of_eq le.symm) sp f t
  refine ⟨_,?_,f',fun j m=>t' _ m ?_⟩
  · rw [le,show 8+187*(g.rows.length+g.cols.length)=(4+g.rows.length*187)+(4+g.cols.length*187) by omega]
    exact .both e e'
  rw [←le]
  exact List.idxOf_lt_length_iff.mpr m
#print axioms install

end Tint.Return
end WordRAM.Native.Low32.Chrono

