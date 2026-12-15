import WordAuditPacking
import WordAddressPrice
import WordCPUProbe
import WordCPUFork
import WordAuditPositions
-- WordAuditBindGram.lean

namespace WordAudit.Foreign.Exact
open WordRAM
variable {b m r w p q c i j:Nat} {V:Store} {h:Mem b} {ρ:Env b}

/-- A stable row-directory in the label bank, disjoint from scratch terms.
Address (current physical axis,1,cut handle) stores its live label. -/
def fetch (reg:Reg) : Expr := .load .label (.reg reg) (.reg .scale) (.reg .dig)

def prepare : Cmd :=
  .both (.store .label (.reg .scale) .zero .zero (fetch .outer))
    (.both (.store .label .zero .zero .zero (fetch .inner))
      (.both (.store .coeff (.reg .scale) .zero .zero (.reg .scale))
             (.store .coeff .zero .zero .zero (.reg .old))))

def filled (h:Mem b) (p q:Nat) :=
  put (put (put (put h .label 1 0 0 p) .label 0 0 0 q) .coeff 1 0 0 1) .coeff 0 0 0 (-1)

theorem remains : Keep h (filled h p q) := by
  intro a i j k test
  rcases test with rfl|rfl|⟨e,bound,nz⟩
  · simp [filled,WordRAM.get,put]
  · simp [filled,WordRAM.get,put]
  rcases e with rfl|rfl <;> simp [filled,WordRAM.get,put,idx_eq bound,nz]

theorem oldTable {h':Mem b} (e:Keep h h') (old:Table h V m r w) : Table h' V m r w := by
  constructor
  · intro t tr i im d dw
    rw [e _ _ _ _ (.inl rfl)]
    exact old.digits _ tr _ im _ dw
  · intro t tr i im j jm
    rw [e _ _ _ _ (.inr (.inl rfl))]
    exact old.matrix _ tr _ im _ jm

theorem fill (left:atReg ρ .outer i) (right:atReg ρ .inner j)
    (slot:atReg ρ .dig c) (one:atReg ρ .scale 1) (minus:atReg ρ .old (-1))
    (l:get h .label i 1 c=p) (r:get h .label j 1 c=q) (mreg:Small b m)
    (lp:p<m) (lq:q<m) :
    Exec h ρ prepare (filled h p q) 26 ∧
    Packed (filled h p q) m 1 (WordAudit.pair p q) ∧ Keep h (filled h p q) := by
  have o:atReg ρ .scale (1:Nat):=one
  have po:Small b p:=mreg.down (Nat.le_of_lt lp)
  have qo:Small b q:=mreg.down (Nat.le_of_lt lq)
  have rp:get (put h .label 1 0 0 p) .label j 1 c=q:=by
    rw [read_put _ _ _ right.small o.small slot.small _ _ _ (nat_fits po)]
    simpa using r
  have x:Eval h ρ (fetch .outer) p 4:=by
    rw [←l]
    exact .load (var_read left) (var_read o) (var_read slot)
  have y:Eval (put h .label 1 0 0 p) ρ (fetch .inner) q 4:=by
    rw [←rp]
    exact .load (var_read right) (var_read o) (var_read slot)
  refine ⟨.both (.store (var_read o) zero_read zero_read x)
    (.both (.store zero_read zero_read zero_read y)
    (.both (.store (var_read o) zero_read zero_read (var_read one))
           (.store zero_read zero_read zero_read (var_read minus)))),?_,remains⟩
  refine .cons (.cons .nil lq (by decide) ?_ ?_) lp (by decide) ?_ ?_
  all_goals simp [filled,WordRAM.get,put,idx_eq o.small,idx_eq (@small_zero b),
    decode (nat_fits po),decode (nat_fits qo),decode one.fit,decode minus.fit]

#print axioms fill
end WordAudit.Foreign.Exact
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact
variable {name:Nat→Nat} {top c p q:Nat} {tag:Nat→Nat→Int} {δ:ParityPrice.Lex P}

structure Directory (h:Mem b) (x:Sheet F P) (j:Nat) (name:Nat→Nat)
    (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c top m r w n:Nat) (V:Store) : Prop where
  ages:WordOrbit.Address.Fits x name top
  bound:Small b top
  room:Small b m
  cut:Small b c
  ordered:(order r w).filterMap mapping=(List.range n).reverse
  matrix:Table h V m r w
  wide:Small b 32
  bounded:∀ a d,(V a d).natAbs≤16
  anchor:∃a,a<m ∧ WordRAM.get h .label c 2 2=a
  find:∀i∈chosen x j,∃p,p<m ∧ WordRAM.get h .label (name i) 1 c=p ∧
    ∀a:Nat,WordRAM.get h .label c 2 2=a→∀d,V p d-V a d=((mapping d).map (fun t=>2*tag i t)).getD 0

variable {mapD:Coord→Option Nat} {V:Store} {h:Mem b}

theorem Directory.keep {h':Mem b}
    (dir:Directory h x j name tag mapD c top m r w (grand u) V)
    (two:Small b 2) (kept:Keep h h') :
    Directory h' x j name tag mapD c top m r w (grand u) V := by
  refine ⟨dir.ages,dir.bound,dir.room,dir.cut,dir.ordered,oldTable kept dir.matrix,
    dir.wide,dir.bounded,?_,?_⟩
  · rw [kept .label c 2 2 (.inr (.inr ⟨.inl rfl,two,by decide⟩))]
    exact dir.anchor
  have one:=two.down (by decide : 1≤2)
  intro i mi
  rw [kept .label (name i) 1 c (.inr (.inr ⟨.inl rfl,one,by decide⟩))]
  rw [kept .label c 2 2 (.inr (.inr ⟨.inl rfl,two,by decide⟩))]
  exact dir.find _ mi

theorem Directory.ordering
    (dir:Directory h x j name tag mapD c top m r w (grand u) V)
    (src:Bids (grand u) sc x δ j tag)
    (mi:i∈chosen x j) (mv:v∈chosen x j)
    (left:atReg ρ .outer (name i)) (right:atReg ρ .inner (name v))
    (slot:atReg ρ .dig c) (one:atReg ρ .scale 1) (minus:atReg ρ .old (-1))
    (call:Call ρ 2 r w) (safe:Room b 2 1 16 w) :
    ∃h' z cost, Exec h ρ prepare h' 26 ∧ Keep h h' ∧
      Directory h' x j name tag mapD c top m r w (grand u) V ∧
      Eval h' ρ compareGram z cost ∧ Fits b z ∧ cost≤queryCost r w 2 ∧
      (grade (grand u) (tag i)≤grade (grand u) (tag v) ↔ sign z ≠ .gt) := by
  obtain ⟨p,lp,labP,getP⟩:=dir.find i mi
  obtain ⟨q,lq,labQ,getQ⟩:=dir.find v mv
  obtain ⟨exec,pack,keep⟩:=fill left right slot one minus labP labQ dir.room lp lq
  have dir':=dir.keep call.terms.small keep
  obtain ⟨z,cost,ev,fit,res,fee⟩:=compare_ok call pack dir'.matrix dir'.bounded safe
  let f:=fun d=>2*(tag i d-tag v d)
  have eq:∀d,combination V (pair p q) d=((mapD d).map f).getD 0:=by
    intro d
    obtain ⟨t,_,e⟩:=dir.anchor
    have a:=getP _ e d
    have z:=getQ _ e d
    simp only [pair,combination,f]
    cases eq:mapD d <;> simp [eq] at a z ⊢ <;> omega
  have narrow:WordTags.small32 f (List.range (grand u)).reverse:=by
    intro d _
    have :=(src i mi).1 d
    have :=(src v mv).1 d
    unfold f;omega
  rw [WordPairMachine.project_scan mapD _ _ _ eq,dir.ordered,
    WordTags.radix_agrees f _ narrow,WordRadixTrace.horner_reverse] at res
  refine ⟨_,z,cost,exec,keep,dir',ev,fit,fee,?_⟩
  have scaleD (a:Nat→Int) (ls:List Nat):ParityRoute.code (fun d=>2*a d) ls=2*ParityRoute.code a ls:=by
    induction ls with
    | nil=>rfl
    | cons i is ih=>simp only [ParityRoute.code,ih];omega
  rw [res,WordRadixTrace.sign32_ne_gt,scaleD (fun d=>tag i d-tag v d),subcode]
  unfold grade
  omega

#print axioms Directory.ordering
end Foreign.Exact
end WordAudit
-- WordAuditBindBranch.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

def short (dest:Nat) : List Code :=
  [.capture .outer (.ptr 6),.capture .inner (.ptr 7),
    .execute true prepare,.branch .zero compareGram dest]

structure Equipped (x:Sheet F P) (j:Nat) (H:File b) (name:Nat→Nat)
    (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c top m r w n:Nat) (V:Store) (original:Mem b) : Prop where
  preserved:Keep original H.aux
  store:Directory H.aux x j name tag mapping c top m r w n V
  slot:atReg H.env .dig c
  one:atReg H.env .scale 1
  minus:atReg H.env .old (-1)
  args:Call H.env 2 r w
  safe:Room b 2 1 16 w

theorem zero_gate {z:Int} (a d:Int) (h:a≤d ↔ sign z ≠ .gt) :
    ((0:Int)<0 ∨ (0:Int)=0 ∧ z≤0) ↔ a≤d := by
  rw [h]
  unfold sign
  split <;> simp_all
  all_goals try omega

theorem short_run (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (mv:v∈chosen x j)
    (l:labelAt σ (.ptr 6)=name i) (p:labelAt σ (.ptr 7)=name v)
    (target:Nat) (a0:WordRAM.Native.fetch prog σ=.capture .outer (.ptr 6))
    (a1:WordRAM.Native.fetch prog (next σ)=.capture .inner (.ptr 7))
    (a2:WordRAM.Native.fetch prog (next (next σ))=.execute true prepare)
    (a3:WordRAM.Native.fetch prog (next (next (next σ)))=.branch .zero compareGram target) :
    ∃H' t,Run C I prog ⟨σ,H⟩
      (.step ⟨if grade (grand u) (tag i)≤grade (grand u) (tag v)
        then go (next (next (next σ))) target else next (next (next (next σ))),H'⟩) t ∧
      Equipped x j H' name tag mapping c top m r w (grand u) V saved ∧
      t≤38+queryCost r w 2 := by
  let A:File b:={H with env:=bind H.env .outer (name i)}
  let B:File b:={A with env:=bind A.env .inner (name v)}
  have e₀:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,A⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a0]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [l] at e
    exact e
  have e₁:WordRAM.Native.Tick C I prog ⟨next σ,A⟩ (.step ⟨next (next σ),B⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a1]
    have e:=Do.capture (C:=C) (I:=I) (σ:=next σ) (H:=A) .inner (.ptr 7)
    have t:labelAt (next σ) (.ptr 7)=name v:=p
    rw [t] at e
    exact e
  have oi:Small b (name i):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mi).1))
  have ov:Small b (name v):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mv).1))
  have L:atReg B.env .outer (name i):=by simp [B,A,atReg,WordRAM.bind,decode (nat_fits oi)]
  have R:atReg B.env .inner (name v):=by simp [B,atReg,WordRAM.bind,decode (nat_fits ov)]
  have E:Equipped x j B name tag mapping c top m r w (grand u) V saved :=
    ⟨eq.preserved,eq.store,eq.slot,eq.one,eq.minus,⟨eq.args.terms,eq.args.blocks,eq.args.width⟩,eq.safe⟩
  obtain ⟨X,z,q,run,steady,stored,ev,_,fee,result⟩:=
    E.store.ordering src mi mv L R E.slot E.one E.minus E.args E.safe
  let Y:=B.save true X
  have e₂:WordRAM.Native.Tick C I prog ⟨next (next σ),B⟩ (.step ⟨next (next (next σ)),Y⟩) 27:=by
    unfold WordRAM.Native.Tick
    simp only [a2];exact .execute run
  have branch:=Do.branch (C:=C) (I:=I) (σ:=next (next (next σ))) (H:=Y)
    (target:=target) Eval.zero ev
  unfold WordRAM.Native.chosen at branch
  have flip:z≤0 ↔ grade (grand u) (tag i)≤grade (grand u) (tag v):=by simpa using zero_gate _ _ result
  simp [flip] at branch
  refine ⟨Y,_,.more e₀ (.more e₁ (.more e₂ (.one (p:=1+q+4) ?_))),
    ⟨E.preserved.trans steady,stored,E.slot,E.one,E.minus,E.args,E.safe⟩,by omega⟩
  unfold WordRAM.Native.Tick
  simp only [a3]
  exact branch

#print axioms short_run
end Foreign.Exact
end WordAudit
-- WordAuditBindDigit.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact
open PortEpoch.Physical.Sparse (bitReal)

def primary : Expr :=
  .load .digit (.load .label (.reg .ti) (.reg .terms) .zero)
    (fetch .outer) (.load .label (.reg .ti) (.reg .blocks) .zero)

def tipHandle : Expr := .load .label (.reg .dig) (.reg .terms) (.reg .terms)

def anchorCell : Expr :=
  .load .digit (.load .label (.reg .ti) (.reg .terms) .zero)
    tipHandle (.load .label (.reg .ti) (.reg .blocks) .zero)

def readTag : Expr := .add primary (.mul (.reg .old) anchorCell)

def mask : Expr :=
  .mul (.load .coeff (.reg .ti) (.reg .scale) .zero)
    (.mul (.load .coeff (.reg .ti) (.reg .terms) (.reg .dig))
          (.load .coeff (.reg .ti) (.reg .blocks) (.reg .inner)))

def diff : Expr := .add readTag (.mul (.reg .old) mask)
def replace : Expr := .test diff (.reg .hit) diff
def line : Expr := .fold .ti .hit (.reg .labels) replace

def bit (b:Bool) : Int := if b then 1 else 0

structure Layout (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (h:Mem b) (mapping:Coord→Option Nat) (r w c g:Nat) : Prop where
  orientation:∀d<grand u,WordRAM.get h .coeff d 1 0=2*ForestLine.coeff x.pre.line.desk.shelf.B d
  owner:∀d<grand u,WordRAM.get h .coeff d 2 c=bit (x.book.sets j (2*d))
  active:∀d<grand u,WordRAM.get h .coeff d 3 g=
    bit (decide (2*d∈bitReal sc u x.pre.line x.book k))
  place:∀d<grand u,∃a l,a<r ∧ l<w ∧ mapping (a,l)=some d ∧
    WordRAM.get h .label d 2 0=a ∧ WordRAM.get h .label d 3 0=l

structure Registers (ρ:Env b) (axis c g:Nat) : Prop where
  one:atReg ρ .scale (1:Nat)
  two:atReg ρ .terms (2:Nat)
  three:atReg ρ .blocks (3:Nat)
  minus:atReg ρ .old (-1)
  atAxis:atReg ρ .outer axis
  child:atReg ρ .dig c
  parent:atReg ρ .inner g
  four:Small b 4

variable {top c g d:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P} {h:Mem b}

theorem bound_cell (B L:List Nat) (d:Nat) :
    -2≤Slice.digits B L d ∧ Slice.digits B L d≤2 := by
  have e:=Reopen.Gauge.smallCoeff B d
  unfold Slice.digits;split <;> omega

theorem getTag (dir:Directory h x j name tag mapping c top m r w (grand u) V)
    (lay:Layout sc u x k j h mapping r w c g)
    (reg:Registers ρ (name i) c g) (mi:i∈chosen x j)
    (hd:d<grand u) (ix:atReg ρ .ti d) :
    Eval h ρ readTag (2*tag i d) 29 := by
  obtain ⟨a,l,ha,hl,eq,ra,rl⟩:=lay.place d hd
  obtain ⟨p,sm,e,v⟩:=dir.find i mi
  have fa:Eval h ρ (.load .label (.reg .ti) (.reg .terms) .zero) a 4:=by
    rw [←ra];exact .load (var_read ix) (var_read reg.two) zero_read
  have fl:Eval h ρ (.load .label (.reg .ti) (.reg .blocks) .zero) l 4:=by
    rw [←rl];exact .load (var_read ix) (var_read reg.three) zero_read
  have fp:Eval h ρ (fetch .outer) p 4:=by
    rw [←e];exact .load (var_read reg.atAxis) (var_read reg.one) (var_read reg.child)
  obtain ⟨t,tm,ref⟩:=dir.anchor
  have ft:Eval h ρ tipHandle t 4:=by
    rw [←ref];exact .load (var_read reg.child) (var_read reg.two) (var_read reg.two)
  have lval:Eval h ρ primary (V p (a,l)) 13:=by
    rw [←dir.matrix.digits _ ha _ sm _ hl]
    exact .load fa fp fl
  have rval:Eval h ρ anchorCell (V t (a,l)) 13:=by
    rw [←dir.matrix.digits _ ha _ tm _ hl]
    exact .load fa ft fl
  have sub:2*tag i d=V p (a,l)+ -1*V t (a,l):=by
    have hit:=v _ ref (a,l)
    rw [eq] at hit
    simp at hit
    omega
  have a1:=dir.bounded p (a,l)
  have a2:=dir.bounded t (a,l)
  have fit:=dir.wide
  unfold Small at fit
  rw [sub]
  exact .add lval (.mul (var_read reg.minus) rval (by unfold Fits;omega)) (by unfold Fits;omega)

theorem getMask (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (lay:Layout sc u x k j h mapping r w c g)
    (reg:Registers ρ i c g) (hd:d<grand u) (ix:atReg ρ .ti d) :
    Eval h ρ mask (2*destination sc u x k j d) 14 := by
  let a:=bit (x.book.sets j (2*d))
  let b₀:=bit (decide (2*d∈bitReal sc u x.pre.line x.book k))
  let z:=2*ForestLine.coeff x.pre.line.desk.shelf.B d
  have fits:=reg.four
  have az:Fits b (a*b₀):=by
    have ea:a=1 ∨ a=0:=by unfold a bit;split <;> simp
    have eb:b₀=1 ∨ b₀=0:=by unfold b₀ bit;split <;> simp
    rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f]
    all_goals exact fits.down (by decide)
  have eq:2*destination sc u x k j d=z*(a*b₀):=by
    rw [target_cell pre mj k hd]
    by_cases own:x.book.sets j (2*d)=true <;>
      by_cases act:2*d∈bitReal sc u x.pre.line x.book k <;> simp [a,b₀,z,bit,own,act]
  have dz:=bound_cell x.pre.line.desk.shelf.B
    (Slice.reals u x.book j ((bitReal sc u x.pre.line x.book k).filter (x.book.sets j))) d
  have fit:Fits b (2*destination sc u x k j d):=by
    unfold Fits destination
    unfold Small at fits
    omega
  unfold z a b₀ at eq
  unfold a b₀ at az
  rw [eq,←lay.orientation d hd,←lay.owner d hd,←lay.active d hd] at fit ⊢
  rw [←lay.owner d hd,←lay.active d hd] at az
  exact .mul (.load (var_read ix) (var_read reg.one) zero_read)
    (.mul (.load (var_read ix) (var_read reg.two) (var_read reg.child))
      (.load (var_read ix) (var_read reg.three) (var_read reg.parent)) az) fit

theorem Registers.iter (s:Registers ρ i c g) (d:Nat) (z:Int) :
    Registers (bind2 ρ .ti .hit d z) i c g :=
  ⟨saved s.one (by decide) (by decide),saved s.two (by decide) (by decide),
    saved s.three (by decide) (by decide),saved s.minus (by decide) (by decide),
    saved s.atAxis (by decide) (by decide),saved s.child (by decide) (by decide),
    saved s.parent (by decide) (by decide),s.four⟩

theorem scan_exact (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (dir:Directory h x j name tag mapping c top m r w (grand u) V)
    (lay:Layout sc u x k j h mapping r w c g)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j)
    (reg:Registers ρ (name i) c g) (count:atReg ρ .labels (grand u)) :
    ∃ z t, Eval h ρ line z t ∧ Fits b z ∧ t≤4+96*grand u ∧
      (grade (grand u) (tag i)≤grade (grand u) (destination sc u x k j) ↔ sign z ≠ .gt) ∧
      (grade (grand u) (tag i)=grade (grand u) (destination sc u x k j) ↔ z=0) := by
  let target:=fun d=>2*destination sc u x k j d
  let f:=fun d=>2*tag i d + -target d
  have low (d:Nat) : -4≤target d ∧ target d≤4:=by
    have sm : -2≤destination sc u x k j d ∧ destination sc u x k j d≤2:=bound_cell _ _ _
    unfold target;omega
  have cap (d:Nat) : -8≤f d ∧ f d≤8:=by
    have :=(src i mi).1 d
    have :=low d
    unfold f;omega
  have unit (d:Nat) (hd:d<grand u) (z:Int) :
      Eval h (bind2 ρ .ti .hit d z) diff (f d) 46:=by
    have r':=reg.iter d z
    have ix:atReg (bind2 ρ .ti .hit d z) .ti d:=
      counter (count.small.down (Nat.le_of_lt hd)) (by decide)
    have tagEv:=getTag dir lay r' mi hd ix
    have maskEv:Eval h (bind2 ρ .ti .hit d z) mask (target d) 14:=getMask pre mj lay r' hd ix
    have fits:=dir.wide
    unfold Small at fits
    have := low d
    have := cap d
    have mg: Fits b (-1*target d):=by rw [Int.neg_one_mul];unfold Fits;omega
    have fit: Fits b (f d):=by unfold Fits;omega
    have out:=Eval.mul (var_read r'.minus) maskEv mg
    rw [Int.neg_one_mul] at out
    exact .add tagEv out fit
  have aux (n:Nat) (hn:n≤grand u) :
      ∃z cost, Iter h ρ .ti .hit replace n z cost ∧ Fits b z ∧ cost≤1+96*n ∧
        sign z=WordGram.lexSign f (List.range n).reverse := by
    induction n with
    | zero => exact ⟨0,1,.start,fits_zero,by decide,rfl⟩
    | succ n ih =>
      obtain ⟨z,cost,run,fit,q,sgn⟩:=ih (by omega)
      have hd:n<grand u:=hn
      have e:=unit n hd z
      have ix:=count.small.down (Nat.le_of_lt hd)
      rw [List.range_succ,List.reverse_append]
      by_cases zero:f n=0
      · rw [zero] at e
        have keep:Eval h (bind2 ρ .ti .hit n z) replace z 48:=
          .yes e (var_read (accumulator fit))
        exact ⟨z,_,.step run ix fit keep,fit,by omega,
          by simp [WordGram.lexSign,zero,sgn]⟩
      have take:Eval h (bind2 ρ .ti .hit n z) replace (f n) 93:=.no e zero e
      have fresh:Fits b (f n):=dir.wide.down (by have:=cap n;omega)
      exact ⟨_,_,.step run ix fit take,fresh,by omega,
        by simp [WordGram.lexSign,zero,sign]⟩
  obtain ⟨z,cost,go,fit,q,sgn⟩:=aux _ (Nat.le_refl _)
  refine ⟨z,_,.fold (var_read count) go,fit,by omega,?_⟩
  have little:WordTags.small32 f (List.range (grand u)).reverse:=by
    intro d _;have :=cap d;omega
  have ze (a:Int):WordTags.sign32 a=.eq ↔ a=0:=by
    unfold WordTags.sign32;split <;> simp_all
    split <;> simp_all
  rw [←sign_zero (z:=z),sgn,WordTags.radix_agrees _ _ little,WordRadixTrace.horner_reverse,WordRadixTrace.sign32_ne_gt,ze]
  have ef:f=(fun d=>2*(tag i d-destination sc u x k j d)):=funext fun d=>by unfold f target;omega
  have scaleD (a:Nat→Int) (ls:List Nat):ParityRoute.code (fun d=>2*a d) ls=2*ParityRoute.code a ls:=by
    induction ls with
    | nil=>rfl
    | cons i is ih=>simp only [ParityRoute.code,ih];omega
  rw [ef,scaleD (fun d=>tag i d-destination sc u x k j d),subcode]
  unfold grade
  omega
#print axioms scan_exact
#print axioms getMask
end Foreign.Exact
end WordAudit
-- WordAuditBindSweepSort.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

def store (src pc:Nat) : List Code :=
  [.ordinary (.mov (.ptr 8) (.ptr src)), .ordinary (.inc (.reg src) (.reg src)),
   .ordinary (.inc (.reg 8) (.reg 8)), .ordinary (.jump pc)]

def code (pc done:Nat) : List Code :=
  [.ordinary (.le (.reg 9) (.reg 6) (pc+6)),
   .ordinary (.le (.reg 10) (.reg 7) (pc+11))] ++ short (pc+11) ++
  [.ordinary (.le (.reg 10) (.reg 7) done)] ++
   store 7 pc ++ store 6 pc

def pushed (σ:State b f) (src pc:Nat) :=
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  go (set (set t src (index σ src+1)) 8 (index σ 8+1)) pc

theorem ptr (σ:State b f) (i:Nat) :
    socket σ (.ptr i) = idx b (index σ i) := by
  apply Fin.ext
  exact (idx_eq (σ.ix (idx b i)).isLt).symm

theorem value (σ:State b f) (i:Nat) :
    labelAt σ (.ptr i) = index σ (index σ i) := by
  unfold labelAt
  rw [ptr];rfl

theorem inside (σ:State b f) (i:Nat) : Small b (index σ i):=(σ.ix (idx b i)).isLt

theorem cell {i k:Nat} (hi:Small b i) (hk:Small b k) :
    index (si σ (.ptr 8) k) i = if i=index σ 8 then k else index σ i := by
  simp only [index,si,ParityMachine.put,ptr]
  have test:idx b i=idx b (index σ 8) ↔ i=index σ 8:=by
    rw [Fin.ext_iff,idx_eq hi,idx_eq (inside σ 8)]
  change (if idx b i = idx b (index σ 8) then idx b k else σ.ix (idx b i)).val =
    if i=index σ 8 then k else index σ i
  by_cases e:i=index σ 8
  · rw [ite_eq_left (test.mpr e),ite_eq_left e,idx_eq hk]
  rw [ite_eq_right (mt test.mp e),ite_eq_right e]
  rfl

theorem cells {i:Nat} (cap:10<index σ 8) (chosen:src=6 ∨ src=7)
    (s:Small b (index σ src+1)) (d:Small b (index σ 8+1)) (hi:Small b i) :
    index (pushed σ src pc) i =
      if i=8 then index σ 8+1 else if i=src then index σ src+1 else
      if i=index σ 8 then labelAt σ (.ptr src) else index σ i := by
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  have hs:Small b src:=d.down (by omega)
  have h8:Small b 8:=d.down (by omega)
  change index (set (set t src _) 8 _) i=_
  split
  next h => subst i; exact set_ok d
  next h =>
    rw [Probe.set_index hi h8 h]
    split
    next eq => subst i;exact set_ok s
    next eq =>
      rw [Probe.set_index hi hs eq]
      exact cell hi (show Small b (labelAt σ (.ptr src)) from (σ.ix _).isLt)

theorem write_run (L:Lines b pos (store src pc) prog) (atPc:σ.pc.val=pos)
    (cap:10<index σ 8) (chosen:src=6 ∨ src=7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ src pc,H⟩) 4 := by
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  let y:=set t src (index σ src+1)
  let z:=set y 8 (index σ 8+1)
  have limit:Small b (pos+4):=L.cap
  have one:t.pc.val=pos+1:=nextpc atPc (limit.down (by omega))
  have two:y.pc.val=pos+2:=setpc one (limit.down (by omega))
  have three:z.pc.val=pos+3:=setpc two (limit.down (by omega))
  have hs:Small b src:=(inside σ 8).down (by omega)
  have h8:Small b 8:=(inside σ 8).down (by omega)
  have key (i:Nat) (small:Small b i) (ne:i≠index σ 8) :
      index t i=index σ i:=by
    apply Eq.trans (cell small (show Small b (labelAt σ (.ptr src)) from (σ.ix _).isLt))
    exact ite_eq_right ne
  have hit:index y 8=index σ 8:=(Probe.set_index h8 hs (by omega)).trans (key 8 h8 (by omega))
  have step:index t src=index σ src:=key _ hs (by omega)
  refine .more (L.issue (i:=0) (op:=.mov (.ptr 8) (.ptr src)) (τ:=t)
    (by simp [store]) atPc rfl rfl) (.more (L.issue (i:=1) (op:=.inc (.reg src) (.reg src))
    (τ:=y) (by simp [store]) one rfl ?_) (.more (L.issue (i:=2) (op:=.inc (.reg 8) (.reg 8))
    (τ:=z) (by simp [store]) two rfl ?_) (.one (L.issue (i:=3) (op:=.jump pc)
    (by simp [store]) three rfl rfl))))
  · change Next.step (set t src (index t src+1))=_
    rw [step]
  · change Next.step (set y 8 (index y 8+1))=_
    rw [hit]


def cellPC (src pc:Nat) := if src=6 then pc+11 else pc+7

theorem sub (L:Lines b pc (code pc done) prog) (chosen:src=6 ∨ src=7) :
    Lines b (cellPC src pc) (store src pc) prog := by
  have len:Small b (pc+15):=L.cap
  constructor
  · change Small b (cellPC src pc+4)
    apply len.down
    unfold cellPC
    split <;> omega
  intro i hi
  change i<4 at hi
  rcases chosen with rfl|rfl
  · change prog.getD (pc+11+i) _=_
    rw [Nat.add_assoc,L.line _ (show 11+i<15 by omega)]
    have h:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  change prog.getD (pc+7+i) _=_
  rw [Nat.add_assoc,L.line _ (show 7+i<15 by omega)]
  have h:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem tick₀ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 9≤index σ 6 then go σ (pc+6)
      else next σ,H⟩) 1 := by
  apply L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) (pc+6)) (show 0<15 by decide) atPc rfl
  change Next.step (if index σ 9≤index σ 6 then _ else _) = _
  rfl

theorem tick₁ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc+1) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 10≤index σ 7 then go σ (pc+11)
      else next σ,H⟩) 1 := by
  apply L.issue (i:=1) (op:=.le (.reg 10) (.reg 7) (pc+11)) (show 1<15 by decide) atPc rfl
  rfl

theorem tick₆ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc+6) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 10≤index σ 7 then go σ done
      else next σ,H⟩) 1 := by
  apply L.issue (i:=6) (op:=.le (.reg 10) (.reg 7) done) (show 6<15 by decide) atPc rfl
  rfl

theorem push_ready {H':File b} {start:Nat} (L:Lines b pc (code pc done) prog)
    (step:Run C I prog ⟨σ,H⟩ (.step ⟨go σ (cellPC src pc),H'⟩) start)
    (cap:10<index σ 8) (chosen:src=6 ∨ src=7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ src pc,H'⟩) (start+4) := by
  have W:=sub L chosen
  have h:Small b (cellPC src pc):=W.cap.down (Nat.le_add_right _ _)
  have e : (go σ (cellPC src pc)).pc.val=cellPC src pc:=idx_eq h
  have act:=write_run (H:=H') (C:=C) (I:=I) W e cap chosen
  have id:pushed (go σ (cellPC src pc)) src pc=pushed σ src pc:=rfl
  rw [id] at act
  exact step.append act


theorem stepEq {pos:Nat} (p:τ.pc.val=pos) (e:τ.ix=σ.ix) (d:τ.data=σ.data) (o:τ.out=σ.out) :
    τ=go σ pos := by
  have pc:τ.pc=idx b pos:=by
    rw [←p]
    exact Fin.ext (idx_eq τ.pc.isLt).symm
  cases τ;cases σ;congr

theorem both_over (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 9≤index σ 6) (r:index σ 10≤index σ 7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ done,H⟩) 2 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_left l] at e
  have pc6:(go σ (pc+6)).pc.val=pc+6:=idx_eq (lim.down (by omega))
  have f:=tick₆ (H:=H) (C:=C) (I:=I) L pc6
  have test:index (go σ (pc+6)) 10≤index (go σ (pc+6)) 7:=r
  rw [ite_eq_left test] at f
  exact .more e (.one f)

theorem right_only (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 9≤index σ 6) (r:index σ 7<index σ 10) (cap:10<index σ 8) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ 7 pc,H⟩) 6 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_left l] at e
  have pc6:(go σ (pc+6)).pc.val=pc+6:=idx_eq (lim.down (by omega))
  have f:=tick₆ (H:=H) (C:=C) (I:=I) L pc6
  have test:¬index (go σ (pc+6)) 10≤index (go σ (pc+6)) 7:=Nat.not_le_of_gt r
  rw [ite_eq_right test] at f
  have id:next (go σ (pc+6))=go σ (cellPC 7 pc):=
    stepEq (nextpc pc6 (lim.down (by omega))) rfl rfl rfl
  rw [id] at f
  exact push_ready (start:=2) L (.more e (.one f)) cap (.inr rfl)

theorem left_only (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (r:index σ 10≤index σ 7) (cap:10<index σ 8) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ 6 pc,H⟩) 6 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_right (Nat.not_le_of_gt l)] at e
  have f:=tick₁ (H:=H) (C:=C) (I:=I) L (nextpc atPc (lim.down (by omega)))
  have test:index (next σ) 10≤index (next σ) 7:=r
  rw [ite_eq_left test] at f
  exact push_ready (start:=2) L (.more e (.one f)) cap (.inl rfl)
#print axioms right_only
#print axioms write_run
end Foreign.Exact.Merge
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

def key (n:Nat) (tag:Nat→Nat→Int) (i:Nat):=grade n (tag i)
def side (n:Nat) (tag:Nat→Nat→Int) (i v:Nat) :=
  if key n tag i≤key n tag v then 6 else 7

theorem live (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (r:index σ 7<index σ 10) :
    Run C I prog ⟨σ,H⟩ (.step ⟨next (next σ),H⟩) 2 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_right (Nat.not_le_of_gt l)] at e
  have f:=tick₁ (H:=H) (C:=C) (I:=I) L (nextpc atPc (lim.down (by omega)))
  have test:¬index (next σ) 10≤index (next σ) 7:=Nat.not_le_of_gt r
  rw [ite_eq_right test] at f
  exact .more e (.one f)

theorem contest (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (rgt:index σ 7<index σ 10) (cap:10<index σ 8)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (mv:v∈chosen x j)
    (li:labelAt σ (.ptr 6)=name i) (lv:labelAt σ (.ptr 7)=name v) :
    ∃H' t,Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ (side (grand u) tag i v) pc,H'⟩) t ∧
      Equipped x j H' name tag mapping c top m r w (grand u) V saved ∧ t≤45+queryCost r w 2 := by
  have lim:Small b (pc+15):=L.cap
  let a:=next (next σ)
  have t2:a.pc.val=pc+2:=nextpc (nextpc atPc (lim.down (by omega))) (lim.down (by omega))
  have t3:(next a).pc.val=pc+3:=nextpc t2 (lim.down (by omega))
  have t4:(next (next a)).pc.val=pc+4:=nextpc t3 (lim.down (by omega))
  have t5:(next (next (next a))).pc.val=pc+5:=nextpc t4 (lim.down (by omega))
  have t6:(next (next (next (next a)))).pc.val=pc+6:=nextpc t5 (lim.down (by omega))
  obtain ⟨Y,n,go',stable,fee⟩:=short_run (C:=C) (I:=I) (prog:=prog) (σ:=a) eq src mi mv li lv (pc+11)
    (by unfold WordRAM.Native.fetch;rw [t2,L.line 2 (show 2<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t3,L.line 3 (show 3<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t4,L.line 4 (show 4<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t5,L.line 5 (show 5<15 by decide)];rfl)
  have e:= (live L atPc l rgt).append go'
  by_cases yes:key (grand u) tag i≤key (grand u) tag v
  · rw [side,ite_eq_left yes]
    unfold key at yes
    rw [ite_eq_left yes] at e
    exact ⟨Y,_,push_ready (src:=6) L e cap (.inl rfl),stable,by omega⟩
  rw [side,ite_eq_right yes]
  unfold key at yes
  rw [ite_eq_right yes] at e
  let τ:=next (next (next (next a)))
  have f:=tick₆ (H:=Y) (C:=C) (I:=I) (σ:=τ) L t6
  have test:¬index τ 10≤index τ 7:=Nat.not_le_of_gt rgt
  rw [ite_eq_right test] at f
  have id:next τ=go σ (cellPC 7 pc):=stepEq (nextpc t6 (lim.down (by omega))) rfl rfl rfl
  rw [id] at f
  exact ⟨Y,_,push_ready (src:=7) L (e.append (.one f)) cap (.inr rfl),stable,by omega⟩


def Loaded (σ:State b f) (pos:Nat) (name:Nat→Nat) (xs:List Nat) :=
  ∀d i,xs[d]?=some i→index σ (pos+d)=name i

structure Deck (σ:State b f) (s:Nat) (name:Nat→Nat) (xs:List Nat) (n:Nat) : Prop where
  base:10<index σ s
  stop:index σ s+xs.length=index σ (s+3)
  guard:index σ s+xs.length≤index σ 8 ∨ index σ 8+n≤index σ s
  contents:Loaded σ (index σ s) name xs

structure Step (σ τ:State b f) (src pc i:Nat) : Prop where
  head:τ.pc.val=pc
  srcOK:src=6 ∨ src=7
  ptr:∀s,s=6 ∨ s=7→index τ s=index σ s+(if s=src then 1 else 0)
  moved:index τ 8=index σ 8+1
  fresh:index τ (index σ 8)=i
  keep:∀d,Small b d→d≠6→d≠7→d≠8→d≠index σ 8→index τ d=index σ d
  matrix:τ.data=σ.data
  output:τ.out=σ.out

theorem written (hpc:Small b pc) (cap:10<index σ 8) (chosen:src=6 ∨ src=7)
    (s:Small b (index σ src+1)) (d:Small b (index σ 8+1)) (slot:labelAt σ (.ptr src)=i) :
    Step σ (pushed σ src pc) src pc i := by
  have get:=fun j h=>cells (pc:=pc) (i:=j) cap chosen s d h
  refine ⟨idx_eq hpc,chosen,?_,?_,?_,?_,rfl,rfl⟩
  · intro t ht
    rw [get t (d.down (by omega))]
    rw [ite_eq_right (show t≠8 by omega)]
    by_cases same:t=src
    · subst t;simp
    simp [same,show t≠index σ 8 by omega]
  · rw [get 8 (d.down (by omega)),ite_eq_left rfl]
  · rw [get _ (inside σ 8),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,slot]
  intro j hj h6 h7 h8 no
  rw [get j hj,ite_eq_right h8,ite_eq_right (by omega),ite_eq_right no]

theorem Deck.head (D:Deck σ src name (i::xs) d) :
    labelAt σ (.ptr src)=name i := by
  rw [value];exact D.contents 0 i rfl

theorem Deck.small (D:Deck σ src name (i::xs) d) :
    Small b (index σ src+1) := by
  have s:=D.stop
  rw [List.length_cons] at s
  exact (inside σ (src+3)).down (by omega)

theorem Deck.advance {s:Nat} (old:Deck σ s name xs (d+1)) (ok:s=6 ∨ s=7)
    (h:Step σ τ src pc i) (out:10<index σ 8)
    (split:xs=(xs.take (if s=src then 1 else 0))++ys)
    (len:xs.length=ys.length+(if s=src then 1 else 0)) :
    Deck τ s name ys d := by
  let a:=if s=src then 1 else 0
  have stop:=old.stop
  have base:=old.base
  have bound:Small b (index σ s+xs.length):=by rw [stop];exact inside _ _
  have cap:=h.ptr s ok
  have no:=old.guard
  have back:index τ (s+3)=index σ (s+3):=
    h.keep _ ((inside σ 8).down (by omega)) (by omega) (by omega) (by omega) (by omega)
  have next:=h.moved
  refine ⟨by omega,by omega,by omega,?_⟩
  intro q j hit
  have lt:q<ys.length:=(List.getElem?_eq_some_iff.mp hit).choose
  have la:(xs.take a).length=a:=by rw [List.length_take];unfold a;omega
  have touch:xs[a+q]?=some j:=by
    rw [split,List.getElem?_append_right (by change (xs.take a).length ≤ _;omega)]
    change ys[a+q-(xs.take a).length]?=some j
    rw [la,Nat.add_sub_cancel_left];exact hit
  have read:=old.contents _ _ touch
  change index τ (index τ s+q)=_
  have eq:index τ s+q=index σ s+(a+q):=by unfold a;omega
  rw [eq,h.keep _ (bound.down (by unfold a;omega)) (by omega) (by omega)
    (by omega) (by unfold a;omega)]
  exact read


structure Done (σ τ:State b f) (done n:Nat) (name:Nat→Nat) (out:List Nat) : Prop where
  endPC:τ.pc.val=done
  output:Loaded τ (index σ 8) name out
  consumed:index τ 8=index σ 8+n
  keep:∀d,Small b d→d≠6→d≠7→d≠8→(d<index σ 8 ∨ index σ 8+n≤d)→index τ d=index σ d
  matrix:τ.data=σ.data
  result:τ.out=σ.out

theorem Done.extend {υ:State b f}
    (s:Step σ τ src pc (name i)) (cap:10<index σ 8)
    (r:Done τ υ done d name xs) : Done σ υ done (d+1) name (i::xs) := by
  have e:=s.moved
  refine ⟨r.endPC,?_,by have:=r.consumed;omega,?_,r.matrix.trans s.matrix,r.result.trans s.output⟩
  · intro q j hit
    cases q with
    | zero =>
      have eq:i=j:=Option.some.inj hit
      subst j
      exact (r.keep _ (inside σ 8) (by omega) (by omega) (by omega) (by omega)).trans s.fresh
    | succ q =>
      have held:=r.output q j hit
      rwa [show index σ 8+(q+1)=index τ 8+q by omega]
  intro z small six seven eight off
  exact (r.keep z small six seven eight (by omega)).trans (s.keep z small six seven eight (by omega))

theorem Deck.either (p:Deck σ src name xs d) :
    (xs=[] ∧ index σ (src+3)≤index σ src) ∨
    (xs≠[] ∧ index σ src<index σ (src+3)) := by
  have e:=p.stop
  cases xs with
  | nil => exact .inl ⟨rfl,by simp at e;omega⟩
  | cons => exact .inr ⟨List.cons_ne_nil _ _,by rw [List.length_cons] at e;omega⟩

#print axioms Done.extend
#print axioms Deck.advance
#print axioms contest
end Foreign.Exact.Merge
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {n:Nat}
def mergeFee (r w n:Nat) := 2+n*(45+queryCost r w 2)

theorem merge_run (L:Lines b pc (code pc done) prog) (exit:Small b done)
    (src:Bids (grand u) sc x δ j tag)
    (atPc:σ.pc.val=pc) (cap:10<index σ 8) (space:Small b (index σ 8+n))
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (length:xs.length+ys.length=n)
    (P:Deck σ 6 name xs n) (Q:Deck σ 7 name ys n)
    (h:xs⊆chosen x j) (g:ys⊆chosen x j) :
    ∃τ Y cost, Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Done σ τ done n name (xs.merge ys (compareBy (key (grand u) tag))) ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V saved ∧
      cost≤mergeFee r w n := by
  have lim:Small b (pc+15):=L.cap
  have pc0:Small b pc:=lim.down (by omega)
  let le:=compareBy (key (grand u) tag)
  induction n generalizing xs ys σ H with
  | zero =>
    have l:xs=[]:=List.length_eq_zero_iff.mp (by omega)
    have r:ys=[]:=List.length_eq_zero_iff.mp (by omega)
    subst xs;subst ys
    have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
    have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
    refine ⟨_,_,_,both_over L atPc left right,⟨idx_eq exit,?_,rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      eq,by simp [mergeFee]⟩
    simp [Loaded]
  | succ n ih =>
    have dest:Small b (index σ 8+1):=space.down (by omega)
    have extend (s i:Nat) (Y:File b) (cost:Nat) (hs:s=6 ∨ s=7)
        (path:Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ s pc,Y⟩) cost)
        (state:Equipped x j Y name tag mapping c top m r w (grand u) V saved)
        (fee:cost≤45+queryCost r w 2) (cell:labelAt σ (.ptr s)=name i)
        (ok:Small b (index σ s+1)) (rs ts:List Nat)
        (splitX:xs=xs.take (if 6=s then 1 else 0)++rs)
        (splitY:ys=ys.take (if 7=s then 1 else 0)++ts)
        (lx:xs.length=rs.length+(if 6=s then 1 else 0))
        (ly:ys.length=ts.length+(if 7=s then 1 else 0))
        (answer:xs.merge ys le=i::rs.merge ts le) :
        ∃τ Z total,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Z⟩) total ∧
          Done σ τ done (n+1) name (xs.merge ys le) ∧
          Equipped x j Z name tag mapping c top m r w (grand u) V saved ∧
          total≤mergeFee r w (n+1) := by
      have st:=written pc0 cap hs ok dest cell
      have p':=P.advance (.inl rfl) st cap splitX lx
      have q':=Q.advance (.inr rfl) st cap splitY ly
      have hd:=st.moved
      have next:Small b (index (pushed σ s pc) 8+n):=by
        rw [hd,show index σ 8+1+n=index σ 8+(n+1) by omega]
        exact space
      have len:rs.length+ts.length=n:=by rcases hs with rfl|rfl <;> simp at lx ly <;> omega
      have hr:rs⊆chosen x j:=by
        intro y z
        apply h
        rw [splitX]
        exact List.mem_append_right _ z
      have ht:ts⊆chosen x j:=by
        intro y z
        apply g
        rw [splitY]
        exact List.mem_append_right _ z
      obtain ⟨τ,Z,t,run,out,kept,charge⟩:=ih st.head (by omega) next state len p' q' hr ht
      rw [answer]
      refine ⟨τ,Z,_,path.append run,out.extend st cap,kept,?_⟩
      unfold mergeFee at charge ⊢
      rw [Nat.succ_mul];omega
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at length
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e; omega
        have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
        exact extend 7 v H 6 (.inr rfl) (right_only L atPc left right cap) eq
          (by omega) Q.head Q.small [] vs rfl rfl rfl rfl (by simp)
    | cons i is =>
      have left:index σ 6<index σ 9:=by
        have e:=P.stop;rw [List.length_cons,show 6+3=9 by decide] at e;omega
      cases ys with
      | nil =>
        have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
        exact extend 6 i H 6 (.inl rfl) (left_only L atPc left right cap) eq
          (by omega) P.head P.small is [] rfl rfl rfl rfl (by simp)
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e;omega
        obtain ⟨Y,cost,run,e,t⟩:=contest (C:=C) (I:=I) L atPc left right cap eq src
          (h List.mem_cons_self) (g List.mem_cons_self) P.head Q.head
        by_cases yes:key (grand u) tag i≤key (grand u) tag v
        · rw [side,ite_eq_left yes] at run
          exact extend 6 i Y cost (.inl rfl) run e t P.head P.small is (v::vs) rfl rfl rfl rfl
            (by rw [List.merge];simp [le,compareBy,yes])
        rw [side,ite_eq_right yes] at run
        exact extend 7 v Y cost (.inr rfl) run e t Q.head Q.small (i::is) vs rfl rfl rfl rfl
          (by rw [List.merge];simp [le,compareBy,yes])

#print axioms merge_run
end Foreign.Exact.Merge
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Agenda
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

def feed (reg:Nat) : List Code :=
  [.ordinary (.mov (.reg reg) (.ptr 11)),.ordinary (.inc (.reg 11) (.reg 11))]

def reader (stop pc:Nat) : List Code :=
  [.ordinary (.le (.reg 12) (.reg 11) stop)] ++
  feed 6 ++ feed 7 ++ feed 8 ++ feed 9 ++ feed 10 ++ [.ordinary (.jump pc)]

def advance (σ:State b f) (reg:Nat) :=
  set (set σ reg (labelAt σ (.ptr 11))) 11 (index σ 11+1)

theorem feed_code (L:Lines b start (reader stop pc) prog)
    (rank:6≤src) (last:src≤10) :
    Lines b (start+(1+2*(src-6))) (feed src) prog := by
  have lim:Small b (start+12):=L.cap
  constructor
  · change Small b (start+(1+2*(src-6))+2)
    exact lim.down (by omega)
  intro i hi
  change i<2 at hi
  rw [Nat.add_assoc,L.line _ (show _<12 by omega)]
  have s:src=6 ∨ src=7 ∨ src=8 ∨ src=9 ∨ src=10:=by omega
  have j:i=0 ∨ i=1:=by omega
  rcases s with rfl|rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl <;> rfl

structure Read (σ τ:State b f) (src pos t:Nat) : Prop where
  pc:τ.pc.val=pos+2
  head:index τ src=t
  shifted:index τ 11=index σ 11+1
  keep:∀i,Small b i→i≠11→i≠src→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem feed_run (L:Lines b pos (feed src) prog) (atPc:σ.pc.val=pos)
    (low:src<11) (min:12<index σ 11) (max:Small b (index σ 11+1))
    (record:index σ (index σ 11)=i) :
    Run C I prog ⟨σ,H⟩ (.step ⟨advance σ src,H⟩) 2 ∧ Read σ (advance σ src) src pos i := by
  have lim:Small b (pos+2):=L.cap
  let t:=set σ src (labelAt σ (.ptr 11))
  have first:t.pc.val=pos+1:=setpc atPc (lim.down (by omega))
  have s11:Small b 11:=max.down (by omega)
  have small:Small b src:=max.down (by omega)
  have f:index t 11=index σ 11:=Probe.set_index s11 small (by omega)
  constructor
  · refine .more (L.issue (i:=0) (op:=.mov (.reg src) (.ptr 11)) (τ:=t)
      (show 0<2 by decide) atPc rfl rfl)
      (.one (L.issue (i:=1) (op:=.inc (.reg 11) (.reg 11)) (show 1<2 by decide) first rfl ?_))
    change Next.step (set t 11 (index t 11+1))=_
    rw [f];rfl
  refine ⟨setpc first lim,?_,set_ok max,?_,rfl,rfl⟩
  · unfold advance
    rw [Probe.set_index small s11 (by omega),set_ok (show Small b (labelAt σ (.ptr 11))
      from (σ.ix _).isLt),value,record]
  intro j sj hj ne
  exact (Probe.set_index sj s11 hj).trans (Probe.set_index sj small ne)

structure Raw (σ:State b f) (base:Nat) (ns:List Nat) : Prop where
  lo:12<base
  hi:Small b (base+ns.length)
  head:index σ 11=base
  cells:∀d i,ns[d]?=some i→index σ (base+d)=i

variable {ns:List Nat}

theorem Raw.pull (raw:Raw σ base (i::ns))
    (L:Lines b pos (feed src) prog) (atPc:σ.pc.val=pos)
    (low:src<11) :
    Run C I prog ⟨σ,H⟩ (.step ⟨advance σ src,H⟩) 2 ∧
    Read σ (advance σ src) src pos i ∧ Raw (advance σ src) (base+1) ns := by
  have m:=raw.lo
  have n:=raw.hi
  rw [List.length_cons] at n
  have old:=raw.head
  obtain ⟨r,e⟩:=feed_run (C:=C) (I:=I) (H:=H) L atPc low
    (by omega) (n.down (by omega)) (show index σ (index σ 11)=i by rw [old];exact raw.cells 0 i rfl)
  refine ⟨r,e,by omega,n.down (by omega),by rw [e.shifted,old],?_⟩
  intro d z hit
  have lt:d<ns.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (n.down (by omega)) (by omega) (by omega),show base+1+d=base+(d+1) by omega]
  exact raw.cells _ _ hit

structure Assigned (σ τ:State b f) (s a b₀ o l r:Nat) : Prop where
  atPc:τ.pc.val=s
  left:index τ 6=a
  right:index τ 7=b₀
  target:index τ 8=o
  half:index τ 9=l
  finish:index τ 10=r
  keep:∀i,Small b i→(i<6 ∨ 11<i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

variable {a b₀ o l r₀:Nat}

theorem read_run (L:Lines b start (reader stop pc) prog) (atPc:σ.pc.val=start)
    (room:Small b pc) (more:index σ 11<index σ 12)
    (tape:Raw σ base (a::b₀::o::l::r₀::ns)) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 12 ∧
      Assigned σ τ pc a b₀ o l r₀ ∧ Raw τ (base+5) ns := by
  have lim:Small b (start+12):=L.cap
  have sm:∀i,i≤12→Small b i:=fun i h=>(inside σ 11).down (by have:=tape.lo;have:=tape.head;omega)
  let σ0:=next σ
  have a0:Raw σ0 base (a::b₀::o::l::r₀::ns):=⟨tape.lo,tape.hi,tape.head,tape.cells⟩
  have first:σ0.pc.val=start+1:=nextpc atPc (lim.down (by omega))
  have r0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨σ0,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 12) (.reg 11) stop) (show 0<12 by decide) atPc rfl ?_
    change Next.step (if index σ 12≤index σ 11 then _ else _)=_
    rw [ite_eq_right (Nat.not_le_of_gt more)]
  let σ1:=advance σ0 6
  obtain ⟨r1,p1,a1⟩:=a0.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=6) (by decide) (by decide)) first (by decide)
  let σ2:=advance σ1 7
  obtain ⟨r2,p2,a2⟩:=a1.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=7) (by decide) (by decide)) p1.pc (by decide)
  let σ3:=advance σ2 8
  obtain ⟨r3,p3,a3⟩:=a2.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=8) (by decide) (by decide)) p2.pc (by decide)
  let σ4:=advance σ3 9
  obtain ⟨r4,p4,a4⟩:=a3.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=9) (by decide) (by decide)) p3.pc (by decide)
  let σ5:=advance σ4 10
  obtain ⟨r5,p5,a5⟩:=a4.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=10) (by decide) (by decide)) p4.pc (by decide)
  have end₀:WordRAM.Native.Tick C I prog ⟨σ5,H⟩ (.step ⟨go σ5 pc,H⟩) 1:=
    L.issue (i:=11) (op:=.jump pc) (show 11<12 by decide) p5.pc rfl rfl
  refine ⟨_,.more r0 (r1.append (r2.append (r3.append (r4.append (r5.append (.one end₀)))))),
    ⟨idx_eq room,?_,?_,?_,?_,?_,?_,rfl,rfl⟩,
    ⟨a5.lo,a5.hi,a5.head,a5.cells⟩⟩
  all_goals try change index σ5 _=_
  · rw [p5.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p4.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p3.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p2.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p1.head]
  · rw [p5.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p4.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p3.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p2.head]
  · rw [p5.keep 8 (sm 8 (by decide)) (by decide) (by decide),
        p4.keep 8 (sm 8 (by decide)) (by decide) (by decide),
        p3.head]
  · rw [p5.keep 9 (sm 9 (by decide)) (by decide) (by decide),
        p4.head]
  · rw [p5.head]
  intro i si off
  change index σ5 i=_
  exact (p5.keep i si (by omega) (by omega)).trans
    ((p4.keep i si (by omega) (by omega)).trans
    ((p3.keep i si (by omega) (by omega)).trans
    ((p2.keep i si (by omega) (by omega)).trans (p1.keep i si (by omega) (by omega)))))

#print axioms read_run
#print axioms Raw.pull
end Foreign.Exact.Agenda
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Agenda
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

structure Program (b start stop pc:Nat) (prog:List Code) : Prop where
  read:Lines b start (reader stop pc) prog
  loop:Lines b pc (Merge.code pc start) prog
  finish:Small b stop

def job (p q a l:Nat) := [p,p+a,q,p+a,p+l]

def agenda : Nat→Nat→Nat→Nat→List Nat
  | 0,_,_,_=>[]
  | d+1,p,q,n=>
    let a:=n/2
    agenda d q p a ++ agenda d (q+a) (p+a) (n-a) ++ job p q a n

def seed : Nat→Nat→Nat→Nat
  | 0,_,q=>q
  | d+1,p,q=>seed d q p

theorem seed_shift (d p q a:Nat) : seed d (p+a) (q+a)=seed d p q+a:=by
  induction d generalizing p q with
  | zero=>rfl
  | succ d ih=>exact ih q p

theorem agenda_size (d p q n:Nat) : (agenda d p q n).length+5=5*(2^d):=by
  induction d generalizing p q n with
  | zero=>rfl
  | succ d ih=>
    rw [agenda,Nat.pow_succ]
    simp only [List.length_append,show ∀p q a n,(job p q a n).length=5 from fun _ _ _ _=>rfl]
    have:=ih q p (n/2)
    have:=ih (q+n/2) (p+n/2) (n-n/2)
    omega

def Steps (C:Codec F f) (I:InputROM b f) (prog:List Code)
    (σ:State b f) (H:File b) (τ:State b f) (Y:File b) (k:Nat) :=
  (σ=τ ∧ H=Y ∧ k=0) ∨ Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) k

variable {Y Z:File b} {υ:State b f} {h t:Nat}
theorem Steps.append (s:Steps C I prog σ H τ Y h) (z:Steps C I prog τ Y υ Z t) :
    Steps C I prog σ H υ Z (h+t):=by
  rcases s with ⟨rfl,rfl,rfl⟩|s
  · rw [Nat.zero_add];exact z
  rcases z with ⟨rfl,rfl,rfl⟩|z
  · exact .inr s
  exact .inr (s.append z)

structure Tape (σ:State b f) (start base:Nat) (ns:List Nat) : Prop extends Raw σ base ns where
  pc:σ.pc.val=start
  limit:index σ 12=base+ns.length

structure Area (b bound p q n:Nat) : Prop where
  left:bound≤p
  right:bound≤q
  lo:Small b (p+n)
  hi:Small b (q+n)
  split:p+n≤q ∨ q+n≤p

structure Frame (σ τ:State b f) (p q n:Nat) : Prop where
  keep:∀i,Small b i→(i<6 ∨ 11<i)→(i<p ∨ p+n≤i)→(i<q ∨ q+n≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

variable {ns:List Nat} {p:Nat}

theorem scheduled (L:Program b start stop pc prog)
    (ready:Tape σ start base (job p q xs.length n++ns))
    (region:Area b (base+(job p q xs.length n++ns).length) p q n)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (bids:Bids (grand u) sc x δ j tag)
    (len:xs.length+ys.length=n)
    (ax:Loaded σ p name xs) (ay:Loaded σ (p+xs.length) name ys)
    (hx:xs⊆chosen x j) (hy:ys⊆chosen x j) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ Tape τ start (base+5) ns ∧
      Loaded τ q name (xs.merge ys (compareBy (key (grand u) tag))) ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V saved ∧
      Frame σ τ p q n ∧ cost≤12+mergeFee r w n := by
  have low:=ready.lo
  have lim:=ready.limit
  have atL:=region.left
  have atR:=region.right
  have cap:=region.lo
  have out:=region.hi
  have gap:=region.split
  simp only [List.length_append,show (job p q xs.length n).length=5 by rfl] at lim atL atR
  have more:index σ 11<index σ 12:=by rw [ready.head];omega
  have pcOK:Small b pc:=L.loop.cap.down (Nat.le_add_right _ _)
  obtain ⟨s,e,a,fresh⟩:=read_run (C:=C) (I:=I) (H:=H) L.read ready.pc pcOK more
    (show Raw σ base (p::(p+xs.length)::q::(p+xs.length)::(p+n)::ns) from ready.toRaw)
  have left:Deck s 6 name xs n:=by
    refine ⟨by rw [a.left];omega,by rw [a.left,show 6+3=9 by decide,a.half],
      by rw [a.left,a.target];omega,?_⟩
    rw [a.left]
    intro d i hit
    have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ax d i hit
  have right:Deck s 7 name ys n:=by
    refine ⟨by rw [a.right];omega,by rw [a.right,show 7+3=10 by decide,a.finish];omega,
      by rw [a.right,a.target];omega,?_⟩
    rw [a.right]
    intro d i hit
    have lt:d<ys.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ay d i hit
  obtain ⟨τ,Y,t,run,result,after,bill⟩:=merge_run (C:=C) (I:=I) L.loop
    (L.read.cap.down (Nat.le_add_right _ _)) bids a.atPc
    (by rw [a.target];omega) (by rw [a.target];exact out) eq len left right hx hy
  have endDst:=a.target
  have small:Small b (base+5+ns.length):=fresh.hi
  refine ⟨τ,Y,_,e.append run,⟨⟨fresh.lo,fresh.hi,?_,?_⟩,result.endPC,?_⟩,
    by rw [←a.target];exact result.output,after,⟨?_,result.matrix.trans a.data,
      result.result.trans a.out⟩,Nat.add_le_add_left bill 12⟩
  · rw [result.keep 11 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega)]
    exact fresh.head
  · intro d i hit
    have step:d<ns.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [result.keep _ (small.down (by omega)) (by omega) (by omega) (by omega) (by omega)]
    exact fresh.cells _ _ hit
  · rw [result.keep 12 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega),
      a.keep 12 (small.down (by omega)) (by decide)]
    omega
  intro i si scratch _ disj
  rw [result.keep _ si (by omega) (by omega) (by omega) (by omega)]
  exact a.keep i si scratch

#print axioms scheduled
end Foreign.Exact.Agenda
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Agenda
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

def sortCharge (r w d n:Nat) := 14*(2^d)+n*d*(45+queryCost r w 2)

theorem sorted_run (L:Program b start stop pc prog) (bids:Bids (grand u) sc x δ j tag)
    (d:Nat) (ready:Tape σ start base (agenda d p q xs.length++ns))
    (region:Area b (base+(agenda d p q xs.length++ns).length) p q xs.length)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (source:Loaded σ (seed d p q) name xs)
    (limit:xs.length≤2^d) (subset:xs⊆chosen x j) :
    ∃τ Y cost,Steps C I prog σ H τ Y cost ∧
      Tape τ start (base+(agenda d p q xs.length).length) ns ∧
      Loaded τ q name (sort (compareBy (key (grand u) tag)) d xs).1 ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V saved ∧
      Frame σ τ p q xs.length ∧ cost+14≤sortCharge r w d xs.length := by
  let le:=compareBy (key (grand u) tag)
  induction d generalizing σ H p q xs ns base with
  | zero => exact ⟨σ,H,0,.inl ⟨rfl,rfl,rfl⟩,ready,source,eq,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,
    by simp [sortCharge]⟩
  | succ d ih =>
    let n:=xs.length
    let a:=n/2
    let X:=xs.take a
    let Y:=xs.drop a
    let A:=(sort le d X).1
    let B:=(sort le d Y).1
    let first:=agenda d q p a
    let second:=agenda d (q+a) (p+a) (n-a)
    let tail:=job p q a n
    have la:X.length=a:=by simp [X,a,n];omega
    have lb:Y.length=n-a:=by simp [Y,n]
    have ht:tail.length=5:=rfl
    have fit:X.length≤2^d:=by rw [Nat.pow_succ] at limit;unfold a n at *;omega
    have fit':Y.length≤2^d:=by rw [Nat.pow_succ] at limit;unfold a n at *;omega
    have pa:A.Perm X:=(orderBy (key (grand u) tag) d X fit).1
    have pb:B.Perm Y:=(orderBy (key (grand u) tag) d Y fit').1
    have au:A.length=a:=pa.length_eq.trans la
    have bv:B.length=n-a:=pb.length_eq.trans lb
    have an:a≤n:=by unfold a;omega
    have sp:agenda (d+1) p q xs.length=first++second++tail:=rfl
    have cap:=region.lo
    have hi:=region.hi
    have left:=region.left
    have right:=region.right
    have gap:=region.split
    have lo:=ready.lo
    change Small b (p+n) at cap
    change Small b (q+n) at hi
    change p+n≤q ∨ q+n≤p at gap
    rw [sp] at ready left right ⊢
    simp only [List.length_append] at left right
    have sx:Loaded σ (seed d q p) name X:=by
      intro z i e
      apply source z i
      have lt:z<X.length:=(List.getElem?_eq_some_iff.mp e).choose
      rw [show xs=X++Y from (List.take_append_drop _ _).symm,List.getElem?_append_left lt]
      exact e
    have hx:X⊆chosen x j:=fun _ h=>subset (List.mem_of_mem_take h)
    have hy:Y⊆chosen x j:=fun _ h=>subset (List.mem_of_mem_drop h)
    obtain ⟨τ,U,u₁,ex,tape,loaded,kept,clean,pay⟩:=
      ih (σ:=σ) (H:=H) (xs:=X) (p:=q) (q:=p) (ns:=second++tail++ns) (base:=base)
        (by rw [la];simp only [List.append_assoc] at ready ⊢;exact ready)
        (by rw [la];change Area b (base+(first++(second++tail++ns)).length) q p a
            simp only [List.length_append]
            exact ⟨by omega,by omega,hi.down (by omega),cap.down (by omega),by omega⟩)
        eq sx fit hx
    rw [la] at tape clean pay
    change Tape τ start (base+first.length) (second++tail++ns) at tape
    change Loaded τ p name A at loaded
    have sy:Loaded τ (seed d (q+a) (p+a)) name Y:=by
      rw [seed_shift]
      intro z i hit
      have lt:z<Y.length:=(List.getElem?_eq_some_iff.mp hit).choose
      have orig:xs[a+z]?=some i:=by
        rw [show xs=X++Y from (List.take_append_drop _ _).symm,List.getElem?_append_right (by omega),la,
          Nat.add_sub_cancel_left]
        exact hit
      have place:seed d q p=q ∨ seed d q p=p:=by
        suffices hf:∀l v w, seed l v w=v ∨ seed l v w=w from hf _ _ _
        intro l v w;induction l generalizing v w with
        | zero=>exact .inr rfl
        | succ l hl=>exact (hl w v).symm
      have bound:Small b (seed d q p+a+z):=by
        rcases place with w|w <;> rw [w]
        · exact hi.down (by omega)
        exact cap.down (by omega)
      rw [clean.keep _ bound (by omega) (by omega) (by omega),Nat.add_assoc]
      exact source _ _ orig
    obtain ⟨υ,Z,u₂,ey,tape',loaded',kept',clean',pay'⟩:=
      ih (xs:=Y) (p:=q+a) (q:=p+a) (ns:=tail++ns) (base:=base+first.length)
        (by rw [lb];rw [List.append_assoc] at tape;exact tape)
        (by rw [lb];change Area b (base+first.length+(second++(tail++ns)).length) (q+a) (p+a) (n-a)
            simp only [List.length_append]
            exact ⟨by omega,by omega,hi.down (by omega),cap.down (by omega),by omega⟩)
        kept sy fit' hy
    rw [lb] at tape' clean' pay'
    change Tape υ start (base+first.length+second.length) (tail++ns) at tape'
    change Loaded υ (p+a) name B at loaded'
    have keepA:Loaded υ p name A:=by
      intro z i hit
      have lt:z<A.length:=(List.getElem?_eq_some_iff.mp hit).choose
      rw [clean'.keep _ (cap.down (by omega)) (by omega) (by omega) (by omega)]
      exact loaded z i hit
    have len:A.length+B.length=n:=by omega
    obtain ⟨s,T,cost,run,tape'',out,state,post,fee⟩:=
      scheduled (C:=C) (I:=I) L (n:=n) (xs:=A) (ys:=B)
        (by rw [au];exact tape')
        (by rw [au];change Area b (base+first.length+second.length+(tail++ns).length) p q n
            rw [List.length_append]
            exact ⟨by omega,by omega,cap,hi,gap⟩)
        kept' bids len keepA (by rw [au];exact loaded')
        (fun _ h=>hx (pa.subset h)) (fun _ h=>hy (pb.subset h))
    refine ⟨s,T,_,(ex.append ey).append (.inr run),?_,?_,state,?_,?_⟩
    · rw [List.length_append,List.length_append,ht,
        show base+(first.length+second.length+5)=base+first.length+second.length+5 by omega]
      exact tape''
    · rw [sort]
      change Loaded s q name (merge le n A B).1
      rw [(merged le n A B (Nat.le_of_eq len)).1]
      exact out
    · refine ⟨?_,post.data.trans (clean'.data.trans clean.data),post.out.trans (clean'.out.trans clean.out)⟩
      intro t ht scratch fp fq
      change t<p ∨ p+n≤t at fp
      change t<q ∨ q+n≤t at fq
      rw [post.keep _ ht scratch fp fq,clean'.keep _ ht scratch (by omega) (by omega)]
      exact clean.keep _ ht scratch (by omega) (by omega)
    · have charges:=Nat.add_le_add pay pay'
      unfold sortCharge at charges ⊢
      rw [Nat.add_add_add_comm (14*2^d),←Nat.add_mul (a*d),←Nat.add_mul a, Nat.add_sub_of_le an] at charges
      rw [←Nat.mul_two (14*2^d), Nat.mul_assoc 14] at charges
      unfold mergeFee at fee
      rw [Nat.pow_succ,show xs.length=n by rfl,Nat.mul_succ n d,Nat.add_mul (n*d) n]
      omega


theorem ordered (L:Program b start stop pc prog) (bids:Bids (grand u) sc x δ j tag)
    (d:Nat) (ready:Tape σ start base (agenda d p q xs.length))
    (region:Area b (base+(agenda d p q xs.length).length) p q xs.length)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (source:Loaded σ (seed d p q) name xs)
    (limit:xs.length≤2^d) (subset:xs⊆chosen x j) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      Loaded τ q name (sort (compareBy (key (grand u) tag)) d xs).1 ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V saved ∧
      Frame σ τ p q xs.length ∧ cost≤sortCharge r w d xs.length := by
  obtain ⟨s,Y,cost,moves,tp,out,state,frame,pay⟩:=
    sorted_run (C:=C) (I:=I) (ns:=[]) L bids d (by simpa using ready)
      (by simpa using region) eq source limit subset
  have h:index s 12≤index s 11:=by rw [tp.limit,tp.head];exact Nat.le_refl _
  have fin:WordRAM.Native.Tick C I prog ⟨s,Y⟩ (.step ⟨go s stop,Y⟩) 1:=by
    refine L.read.issue (i:=0) (op:=.le (.reg 12) (.reg 11) stop) (show 0<12 by decide) tp.pc rfl ?_
    change Next.step (if index s 12≤index s 11 then _ else _)=_
    rw [ite_eq_left h]
  refine ⟨go s stop,Y,cost+1,?_,idx_eq L.finish,out,state,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rcases moves with ⟨rfl,rfl,rfl⟩|e
  · exact .one fin
  exact e.append (.one fin)

#print axioms ordered

end Foreign.Exact.Agenda
end WordAudit
-- WordAuditBindSweepFind.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


def code (pc stop:Nat) : List Code := [
  .ordinary (.mov (.reg 6) (.ptr 7)),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.le (.ptr 7) (.reg 2) (pc+8)),
  .capture .outer (.ptr 6),
  .branch .zero line (pc+6),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.mov (.reg 7) (.ptr 7)),
  .ordinary (.jump pc),
  .ordinary (.mov (.reg 6) (.ptr 6)),
  .ordinary (.jump stop)]

structure Desk (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w:Nat) (V:Store) : Prop where
  store:Directory H.aux x j name tag mapping c top m r w (grand u) V
  layout:Layout sc u x k j H.aux mapping r w c g
  slot:atReg H.env .dig c
  parent:atReg H.env .inner g
  count:atReg H.env .labels (grand u)
  one:atReg H.env .scale (1:Nat)
  two:atReg H.env .terms (2:Nat)
  three:atReg H.env .blocks (3:Nat)
  minus:atReg H.env .old (-1)
  four:Small b 4

def target (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) :=
  grade (grand u) (destination sc u x k j)

def update (H:File b) (p:Nat) := {H with env:=WordRAM.bind H.env .outer p}

theorem Desk.updateAt (eq:Desk sc u x k j H name tag mapping c g top m r w V) (p:Nat) :
    Desk sc u x k j (update H p) name tag mapping c g top m r w V :=
  ⟨eq.store,eq.layout,eq.slot,eq.parent,eq.count,eq.one,eq.two,eq.three,eq.minus,eq.four⟩

def fork (σ:State b f) (pc:Nat) (takeRight:Prop) [Decidable takeRight] :=
  if takeRight then go σ (pc+6) else set (go σ (pc+5)) 7 (index σ 7+1)

theorem decideAt (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+3)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (li:labelAt σ (.ptr 6)=name i) :
    ∃t,Run C I prog ⟨σ,H⟩
      (.step ⟨fork σ pc (key (grand u) tag i≤target sc u x k j),update H (name i)⟩) t ∧
      t≤13+96*grand u := by
  have cap:Small b (pc+10):=L.cap
  let Y:=update H (name i)
  have mv:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [atPc,L.line _ (show 3<10 by decide)]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [li] at e
    exact e
  have axis:Small b (name i):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mi).1))
  have reg:Registers Y.env (name i) c g:=
    ⟨eq.one,eq.two,eq.three,eq.minus,by simp [Y,update,atReg,WordRAM.bind,decode (nat_fits axis)],
      eq.slot,eq.parent,eq.four⟩
  obtain ⟨z,t,ev,_,fee,result,_⟩:=scan_exact pre mj eq.store eq.layout src mi reg eq.count
  have branch:=Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=Y) (target:=pc+6) Eval.zero ev
  unfold WordRAM.Native.chosen at branch
  have flip:z≤0 ↔ key (grand u) tag i≤target sc u x k j:=by simpa [Merge.key,target] using zero_gate _ _ result
  simp [flip] at branch
  have pos:(next σ).pc.val=pc+4:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+5:=nextpc pos (cap.down (by omega))
  unfold fork
  split
  next test =>
    rw [ite_eq_left test] at branch
    refine ⟨_,.more mv (.one (p:=1+t+4) ?_),by omega⟩
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [pos,L.line _ (show 4<10 by decide)]
    exact branch
  next test =>
    rw [ite_eq_right test] at branch
    have e:WordRAM.Native.Tick C I prog ⟨next σ,Y⟩ (.step ⟨next (next σ),Y⟩) (1+t+4):=by
      unfold WordRAM.Native.Tick WordRAM.Native.fetch
      rw [pos,L.line _ (show 4<10 by decide)]
      exact branch
    have h:=L.issue (C:=C) (I:=I) (H:=Y) (i:=5) (op:=.inc (.reg 7) (.reg 7))
      (τ:=set (next (next σ)) 7 (index σ 7+1)) (show 5<10 by decide) pos' rfl rfl
    rw [show next (next σ)=go σ (pc+5) from stepEq pos' rfl rfl rfl] at h e
    exact ⟨_,.more mv (.more e (.one h)),by omega⟩

#print axioms decideAt
end Foreign.Exact.Bisect
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


structure Frame (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠6→i≠7→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Frame.trans {υ:State b f} (s:Frame σ τ) (t:Frame τ υ) : Frame σ υ :=
  ⟨fun i h a e=>(t.keep i h a e).trans (s.keep i h a e),t.data.trans s.data,t.out.trans s.out⟩

theorem Frame.move (σ:State b f) (s:Small b i) (e:i=6 ∨ i=7) (j:Nat) :
    Frame σ (set σ i j) := ⟨fun _ h a b=>Probe.set_index h s (by omega),rfl,rfl⟩

structure Row (σ:State b f) (base q right left:Nat) : Prop where
  lo:7<base
  hi:Small b (base+2)
  cell:index σ base=q
  yes:index σ (base+1)=right
  no:index σ (base+2)=left

theorem Row.survives (h:Row σ base q right left) (t:Frame σ τ) : Row τ base q right left := by
  have room:=h.hi
  have :=h.lo
  exact ⟨this,room,(t.keep _ (room.down (by omega)) (by omega) (by omega)).trans h.cell,
    (t.keep _ (room.down (by omega)) (by omega) (by omega)).trans h.yes,
    (t.keep _ room (by omega) (by omega)).trans h.no⟩

theorem fetchRow (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc)
    (row:Row σ base q right left) (ptr:index σ 7=base) (zero:index σ 2=0) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 3 ∧ t.pc.val=(if right=0 then pc+8 else pc+3) ∧
      index t 6=q ∧ index t 7=base+1 ∧ Frame σ t := by
  have cap:Small b (pc+10):=L.cap
  have lo:=row.lo
  have room:=row.hi
  let s:=set σ 6 (labelAt σ (.ptr 7))
  have ms:Frame σ s:=Frame.move σ (room.down (by omega)) (.inl rfl) _
  have s7:index s 7=base:=by
    unfold s
    rw [Probe.set_index (room.down (by omega)) (room.down (by omega)) (by decide),ptr]
  have s6:index s 6=q:=by
    rw [show s=set σ 6 (labelAt σ (.ptr 7)) from rfl,
      set_ok (show Small b (labelAt σ (.ptr 7)) from (σ.ix _).isLt),value,ptr,row.cell]
  let t:=set s 7 (index s 7+1)
  have mt:Frame s t:=Frame.move s (room.down (by omega)) (.inr rfl) _
  have mp:=ms.trans mt
  have t7:index t 7=base+1:=by
    unfold t
    rw [set_ok (room.down (by omega)),s7]
  have t6:index t 6=q:=by
    unfold t
    rw [Probe.set_index (room.down (by omega)) (room.down (by omega)) (by decide),s6]
  have p1:s.pc.val=pc+1:=setpc atPc (cap.down (by omega))
  have p2:t.pc.val=pc+2:=setpc p1 (cap.down (by omega))
  have p3:(next t).pc.val=pc+3:=nextpc p2 (cap.down (by omega))
  have v:labelAt t (.ptr 7)=right:=by rw [value,t7,(row.survives mp).yes]
  have v':index t 2=0:=(mp.keep _ (room.down (by omega)) (by decide) (by decide)).trans zero
  let y:=if right=0 then go t (pc+8) else next t
  have z:Run C I prog ⟨σ,H⟩ (.step ⟨y,H⟩) 3:=by
    refine .more (L.issue (i:=0) (op:=.mov (.reg 6) (.ptr 7)) (τ:=s) (show 0<10 by decide) atPc rfl rfl)
      (.more (L.issue (i:=1) (op:=.inc (.reg 7) (.reg 7)) (τ:=t) (show 1<10 by decide) p1 rfl rfl)
      (.one (L.issue (i:=2) (op:=.le (.ptr 7) (.reg 2) (pc+8)) (show 2<10 by decide) p2 rfl ?_)))
    change Next.step (if labelAt t (.ptr 7)≤index t 2 then _ else _)=_
    simp [v,v',y]
  refine ⟨y,z,?_⟩
  unfold y
  split
  · exact ⟨idx_eq (cap.down (by omega)),t6,t7,⟨mp.keep,mp.data,mp.out⟩⟩
  exact ⟨p3,t6,t7,⟨mp.keep,mp.data,mp.out⟩⟩


theorem leaf (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+8) (fin:Small b stop)
    (large:Small b 6) (read:labelAt σ (.ptr 6)=i) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=stop ∧ index t 6=i ∧ Frame σ t := by
  let s:=set σ 6 (labelAt σ (.ptr 6))
  have cap:Small b (pc+10):=L.cap
  have p9:s.pc.val=pc+9:=setpc atPc (cap.down (by omega))
  have e:=Frame.move σ large (.inl rfl) (labelAt σ (.ptr 6))
  refine ⟨go s stop,.more (L.issue (i:=8) (op:=.mov (.reg 6) (.ptr 6)) (τ:=s)
    (show 8<10 by decide) atPc rfl rfl) (.one (L.issue (i:=9) (op:=.jump stop)
    (show 9<10 by decide) p9 rfl rfl)),idx_eq fin,?_,⟨e.keep,e.data,e.out⟩⟩
  exact (set_ok (σ:=σ) (i:=6) (show Small b (labelAt σ (.ptr 6)) from (σ.ix _).isLt)).trans read

theorem follow (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+6)
    (large:Small b 7) (read:labelAt σ (.ptr 7)=i) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=pc ∧ index t 7=i ∧ Frame σ t := by
  let s:=set σ 7 (labelAt σ (.ptr 7))
  have cap:Small b (pc+10):=L.cap
  have p7:s.pc.val=pc+7:=setpc atPc (cap.down (by omega))
  have e:=Frame.move σ large (.inr rfl) (labelAt σ (.ptr 7))
  refine ⟨go s pc,.more (L.issue (i:=6) (op:=.mov (.reg 7) (.ptr 7)) (τ:=s)
    (show 6<10 by decide) atPc rfl rfl) (.one (L.issue (i:=7) (op:=.jump pc)
    (show 7<10 by decide) p7 rfl rfl)),idx_eq (cap.down (by omega)),?_,⟨e.keep,e.data,e.out⟩⟩
  exact (set_ok (σ:=σ) (i:=7) (show Small b (labelAt σ (.ptr 7)) from (σ.ix _).isLt)).trans read

theorem selected (L:Lines b pc (code pc stop) prog) (row:Row σ base q right left)
    (ptr:index σ 7=base+1) (yes:Prop) [Decidable yes] :
    let t:=fork σ pc yes
    t.pc.val=pc+6 ∧ labelAt t (.ptr 7)=(if yes then right else left) ∧ Frame σ t := by
  have cap:Small b (pc+10):=L.cap
  have lo:=row.lo
  have room:=row.hi
  have s7:Small b 7:=room.down (by omega)
  unfold fork
  split
  · refine ⟨idx_eq (cap.down (by omega)),?_,⟨fun _ _ _ _=>rfl,rfl,rfl⟩⟩
    change labelAt σ (.ptr 7)=right
    rw [value,ptr,row.yes]
  have mf:Frame σ (set (go σ (pc+5)) 7 (index σ 7+1)):=by
    have f:=Frame.move (go σ (pc+5)) s7 (.inr rfl) (index σ 7+1)
    exact ⟨f.keep,f.data,f.out⟩
  refine ⟨setpc (idx_eq (cap.down (show pc+5≤pc+10 by omega))) (cap.down (by omega)),?_,mf⟩
  rw [value,set_ok (room.down (by omega)),ptr]
  have v:=(row.survives mf).no
  rw [ptr] at v
  exact v


theorem descend (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j)
    (row:Row σ base q right left) (ptr:index σ 7=base) (zero:index σ 2=0)
    (test:right≠0) (cell:index σ q=name i) (lo:7<q) (hi:Small b q) :
    ∃τ t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,update H (name i)⟩) t ∧ τ.pc.val=pc ∧
      index τ 7=(if key (grand u) tag i≤target sc u x k j then right else left) ∧
      Frame σ τ ∧ t≤18+96*grand u := by
  obtain ⟨s,init,p,h6,h7,M⟩:=fetchRow (H:=H) (C:=C) (I:=I) L atPc row ptr zero
  rw [ite_eq_right test] at p
  have h:labelAt s (.ptr 6)=name i:=by
    rw [value,h6,M.keep _ hi (by omega) (by omega),cell]
  obtain ⟨cost,middle,fee⟩:=decideAt (C:=C) (I:=I) L p pre mj eq src mi h
  obtain ⟨p6,read,A⟩:=selected L (row.survives M) h7 (key (grand u) tag i≤target sc u x k j)
  obtain ⟨τ,last,pc',h7',B⟩:=follow (C:=C) (I:=I) (H:=update H (name i)) L p6
    (hi.down (by omega)) read
  exact ⟨τ,_,(init.append middle).append last,pc',h7',(M.trans A).trans B,by omega⟩

#print axioms descend

#print axioms selected

#print axioms fetchRow
end Foreign.Exact.Bisect
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


/-- Each record is a column pointer followed by right and left links.
These links depend only on the number of records, not the stored keys. -/
def tree : Nat→Nat→Nat→Nat→List Nat
  | 0,q,_,_=>[q,0,0]
  | d+1,q,n,p=>
    if n≤1 then [q,0,0] else
    let a:=n/2
    let l:=p+3
    let h:=p+6*a
    [q+a,h,l] ++ tree d q a l ++ tree d (q+a) (n-a) h

theorem count (d q n p:Nat) (lo:0<n) (hi:n≤2^d) : (tree d q n p).length+3=6*n := by
  induction d generalizing q n p with
  | zero=>rw [Nat.pow_zero] at hi;rw [show n=1 by omega];rfl
  | succ d ih=>
    rw [Nat.pow_succ] at hi
    by_cases small:n≤1
    · rw [tree,ite_eq_left small]
      simp;omega
    rw [tree,ite_eq_right small]
    have left:=ih q (n/2) (p+3) (by omega) (by omega)
    have right:=ih (q+n/2) (n-n/2) (p+6*(n/2)) (by omega) (by omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

structure Data (σ:State b f) (p:Nat) (xs:List Nat) : Prop where
  lo:7<p
  hi:Small b (p+xs.length)
  cells:Loaded σ p id xs

theorem Data.survives (t:Data σ base xs) (e:Frame σ τ) : Data τ base xs := by
  refine ⟨t.lo,t.hi,?_⟩
  intro d i hit
  have :=t.lo
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (t.hi.down (by omega)) (by omega) (by omega)]
  exact t.cells _ _ hit

theorem Data.cut (t:Data σ base (xs++ys)) :
    Data σ base xs ∧ Data σ (base+xs.length) ys := by
  have h:=t.hi
  rw [List.length_append] at h
  refine ⟨⟨t.lo,h.down (by omega),?_⟩,⟨by have:=t.lo;omega,h.down (by omega),?_⟩⟩
  · intro d i hit
    have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact t.cells _ _ (by rw [List.getElem?_append_left lt,hit])
  intro d i hit
  rw [Nat.add_assoc]
  exact t.cells _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit])

theorem Data.row (t:Data σ base [q,right,left]) : Row σ base q right left :=
  ⟨t.lo,t.hi.down (show base+2≤base+3 by omega),
    t.cells 0 q rfl,t.cells 1 right rfl,t.cells 2 left rfl⟩

theorem Data.root (t:Data σ base (tree (d+1) q n base)) (lo:1<n) (hi:n≤2^(d+1)) :
    let a:=n/2
    let l:=base+3
    let h:=base+6*a
    Row σ base (q+a) h l ∧ Data σ l (tree d q a l) ∧ Data σ h (tree d (q+a) (n-a) h) := by
  intro a l h
  rw [Nat.pow_succ] at hi
  rw [tree,ite_eq_right (by omega : ¬n≤1)] at t
  obtain ⟨r,s⟩:=t.cut
  obtain ⟨b,e⟩:=r.cut
  refine ⟨b.row,e,?_⟩
  have len:=(count d q a l (by unfold a;omega) (by unfold a;omega))
  rw [List.length_append] at s
  change Data σ (base+(3+(tree d q a l).length)) (tree d (q+a) (n-a) h) at s
  rw [show base+(3+(tree d q a l).length)=h by unfold h;omega] at s
  exact s

theorem kept (lo:7<q) (hi:Small b (q+xs.length)) (src:Loaded σ q name xs) (e:Frame σ τ) :
    Loaded τ q name xs := by
  intro d i hit
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (hi.down (by omega)) (by omega) (by omega)]
  exact src _ _ hit

theorem parts (src:Loaded σ q name xs) (a:Nat) :
    Loaded σ q name (xs.take a) ∧ Loaded σ (q+a) name (xs.drop a) := by
  constructor
  · intro d i hit
    have lt:d<(xs.take a).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_take] at lt
    rw [List.getElem?_take,ite_eq_left (by omega : d<a)] at hit
    exact src _ _ hit
  intro d i hit
  rw [List.getElem?_drop] at hit
  rw [Nat.add_assoc]
  exact src _ _ hit

#print axioms Data.root

/-- In the live branch the target exists. Use the first key of the right half,
so an exact hit always goes right and no final dense equality pass is needed. -/
theorem locate (h:Nat→Int) (t:Int) (rightHead:xs[n]?=some i)
    (order:xs.Pairwise (fun p q=>h p≤h q)) (mv:v∈xs) (hit:h v=t) :
    (h i≤t→v∈xs.drop n ∨ h i=h v ∧ i∈xs.drop n) ∧
    (¬h i≤t→v∈xs.take n) := by
  have next:(xs.drop n)[0]?=some i:=by rw [List.getElem?_drop,Nat.add_zero,rightHead]
  have mi:i∈xs.drop n:=List.mem_of_getElem? next
  have facts:=(List.pairwise_append.mp (show (xs.take n++xs.drop n).Pairwise
    (fun p q=>h p≤h q) by rw [List.take_append_drop];exact order))
  have side:v∈xs.take n ∨ v∈xs.drop n:=List.mem_append.mp (by rw [List.take_append_drop];exact mv)
  constructor
  · intro yes
    rcases side with l|r
    · have :=facts.2.2 v l i mi
      exact .inr ⟨by omega,mi⟩
    exact .inl r
  intro no
  rcases side with l|r
  · exact l
  have lower:h i≤h v:=by
    have ord:=facts.2.1
    cases e:xs.drop n with
    | nil=>rw [e] at r;simp at r
    | cons z zs=>
      rw [e] at next ord r
      simp only [List.getElem?_cons_zero,Option.some.injEq] at next
      subst z
      rcases List.mem_cons.mp r with rfl|rest
      · exact Int.le_refl _
      exact (List.pairwise_cons.mp ord).1 v rest
  omega

#print axioms locate
#print axioms parts
end Foreign.Exact.Bisect
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


theorem singleton (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (tape:Data σ base [q,0,0]) (ptr:index σ 7=base) (zero:index σ 2=0)
    (lo:7<q) (hi:Small b (q+xs.length)) (cells:Loaded σ q name xs)
    (small:xs.length≤1) (win:v∈xs) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 5 ∧ τ.pc.val=stop ∧ index τ 6=name v ∧ Frame σ τ := by
  obtain ⟨s,start,at8,h6,_,e⟩:=fetchRow (C:=C) (I:=I) (H:=H) L atPc tape.row ptr zero
  rw [ite_eq_left rfl] at at8
  have top:xs[0]?=some v:=by
    cases xs with
    | nil=>simp at win
    | cons x tail=>
      have h:tail=[]:=List.eq_nil_of_length_eq_zero (by simpa using small)
      simp [h] at win
      simp [win]
  have read:labelAt s (.ptr 6)=name v:=by
    rw [value,h6]
    exact kept lo hi cells e 0 _ top
  obtain ⟨τ,last,p,h6',clean⟩:=leaf (C:=C) (I:=I) (H:=H) L at8 fin (hi.down (by omega)) read
  exact ⟨τ,start.append last,p,h6',e.trans clean⟩

theorem found (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (tape:Data σ base (tree d q xs.length base)) (ptr:index σ 7=base) (zero:index σ 2=0)
    (lo:7<q) (hi:Small b (q+xs.length)) (cells:Loaded σ q name xs)
    (size:xs.length≤2^d) (subset:xs⊆chosen x j)
    (order:xs.Pairwise (fun p q=>key (grand u) tag p≤key (grand u) tag q))
    (win:v∈xs) (same:key (grand u) tag v=target sc u x k j)
    (uniq:∀a∈chosen x j,key (grand u) tag a=key (grand u) tag v→a=v) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧ index τ 6=name v ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+d*(18+96*grand u) := by
  induction d generalizing σ H q base xs with
  | zero=>
    obtain ⟨τ,run,p,h6,e⟩:=singleton (C:=C) (I:=I) (H:=H) L atPc fin tape ptr zero lo hi cells size win
    exact ⟨τ,H,5,run,p,h6,eq,e,by simp⟩
  | succ d ih=>
    by_cases small:xs.length≤1
    · rw [tree,ite_eq_left small] at tape
      obtain ⟨τ,run,p,h6,e⟩:=singleton (C:=C) (I:=I) (H:=H) L atPc fin tape ptr zero lo hi cells small win
      exact ⟨τ,H,5,run,p,h6,eq,e,by omega⟩
    let a:=xs.length/2
    have a0:0<a:=by unfold a;omega
    have a1:a<xs.length:=by unfold a;omega
    obtain ⟨row,left,right⟩:=tape.root (by omega) size
    let mid:=xs[a]
    have h:xs[a]?=some mid:=List.getElem?_eq_getElem a1
    have mi:mid∈chosen x j:=subset (List.mem_of_getElem? h)
    have branch:=locate (key (grand u) tag) _ h order win same
    obtain ⟨s,t,init,p,head,e,fee⟩:=descend (C:=C) (I:=I) L atPc pre mj eq src mi row ptr zero
      (by have:=tape.lo;omega) (cells a mid h) (by omega) (hi.down (by omega))
    have z:index s 2=0:=(e.keep _ (hi.down (by omega)) (by decide) (by decide)).trans zero
    have use:=parts (kept lo hi cells e) a
    have split:=(List.pairwise_append.mp (show (xs.take a++xs.drop a).Pairwise
      (fun p q=>key (grand u) tag p≤key (grand u) tag q) by rw [List.take_append_drop];exact order))
    rw [Nat.pow_succ] at size
    rw [Nat.succ_mul]
    have lx:(xs.take a).length=a:=by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt a1)]
    have ly:(xs.drop a).length=xs.length-a:=List.length_drop
    by_cases yes:key (grand u) tag mid≤target sc u x k j
    · rw [ite_eq_left yes] at head
      have mem:v∈xs.drop a:=by
        rcases branch.1 yes with b|⟨same',b⟩
        · exact b
        rw [uniq mid mi same'] at b
        exact b
      obtain ⟨τ,Y,cost,run,pc',out,after,clean,pay⟩:=
        ih p (eq.updateAt _) (q:=q+a) (xs:=xs.drop a)
          (by rw [ly];exact right.survives e) head z (by omega)
          (hi.down (by omega)) use.2 (by unfold a at *;omega)
          (fun _ mem=>subset (List.mem_of_mem_drop mem)) split.2.1 mem
      exact ⟨τ,Y,t+cost,init.append run,pc',out,after,e.trans clean,by omega⟩
    rw [ite_eq_right yes] at head
    obtain ⟨τ,Y,cost,run,pc',out,after,clean,pay⟩:=
      ih p (eq.updateAt _) (q:=q) (xs:=xs.take a)
        (by rw [lx];exact left.survives e) head z lo
        (hi.down (by omega)) use.1 (by unfold a at *;omega)
        (fun _ mem=>subset (List.mem_of_mem_take mem)) split.1 (branch.2 yes)
    exact ⟨τ,Y,t+cost,init.append run,pc',out,after,e.trans clean,by omega⟩


open PortChart.Exit.Doorway (Sites)

theorem selected_port (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (size:(chosen x j).length≤2^d)
    (tape:Data σ base (tree d q (chosen x j).length base)) (ptr:index σ 7=base)
    (zero:index σ 2=0) (lo:7<q) (hi:Small b (q+(chosen x j).length))
    (cells:Loaded σ q name (sort (compareBy (key (grand u) tag)) d (chosen x j)).1) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+d*(18+96*grand u) := by
  obtain ⟨mem,same⟩:=digested pre axis sites child sel off src
  obtain ⟨perm,order,_⟩:=orderBy (key (grand u) tag) d (chosen x j) size
  exact found L atPc fin pre child.key eq src d (by rw [perm.length_eq];exact tape) ptr zero lo
    (by rw [perm.length_eq];exact hi) cells (by rw [perm.length_eq];exact size) perm.subset order
    (perm.mem_iff.mpr mem) same (fun _ a h=>distinguish pre sites child src a mem h)

#print axioms selected_port
end Foreign.Exact.Bisect
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


variable {saved:Mem b} {hook p:Nat}

theorem preserve (e:Keep saved H.aux) (large:Small b 3)
    (layout:Layout sc u x k j saved mapping r w c g) :
    Layout sc u x k j H.aux mapping r w c g := by
  have t:Small b 2:=large.down (by decide)
  have s:Small b 1:=large.down (by decide)
  constructor
  · intro i mi
    rw [e .coeff i 1 _ (.inr (.inr ⟨.inr rfl,s,by decide⟩))]
    exact layout.orientation i mi
  · intro i mi
    rw [e .coeff i 2 _ (.inr (.inr ⟨.inr rfl,t,by decide⟩))]
    exact layout.owner i mi
  · intro i mi
    rw [e .coeff i 3 _ (.inr (.inr ⟨.inr rfl,large,by decide⟩))]
    exact layout.active i mi
  · intro i mi
    rw [e .label i 2 _ (.inr (.inr ⟨.inl rfl,t,by decide⟩)),
      e .label i 3 _ (.inr (.inr ⟨.inl rfl,large,by decide⟩))]
    exact layout.place i mi

/-- Register 13 points to the root record, 14 names the active parent, and
15 holds the number of digits. They are unchanged by the preceding sort. -/
def link (pc:Nat) : List Code := [
  .ordinary (.mov (.reg 7) (.reg 13)),
  .capture .inner (.reg 14),
  .capture .labels (.reg 15),
  .lit .blocks 3,
  .ordinary (.jump pc)]

theorem link_run (L:Lines b hook (link pc) prog) (atPc:σ.pc.val=hook) (fin:Small b pc)
    (e:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (layout:Layout sc u x k j saved mapping r w c g)
    (large:Small b 15) (root:index σ 13=base) (parent:index σ 14=g)
    (count:index σ 15=grand u) :
    ∃τ Y,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) 9 ∧ τ.pc.val=pc ∧ index τ 7=base ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧ Frame σ τ := by
  have hi:Small b (hook+5):=L.cap
  have sm:Small b 7:=large.down (by decide)
  have sg:Small b g:=by rw [←parent];exact inside σ 14
  have sn:Small b (grand u):=by rw [←count];exact inside σ 15
  have fit:Fits b (3:Int):=nat_fits (large.down (by decide : 3≤15))
  let s:=set σ 7 (index σ 13)
  let A:File b:={H with env:=WordRAM.bind H.env .inner g}
  let B:File b:={A with env:=WordRAM.bind A.env .labels (grand u)}
  let D:File b:={B with env:=WordRAM.bind B.env .blocks 3}
  let t:=next (next (next s))
  have p1:s.pc.val=hook+1:=setpc atPc (hi.down (by omega))
  have p2:(next s).pc.val=hook+2:=nextpc p1 (hi.down (by omega))
  have p3:(next (next s)).pc.val=hook+3:=nextpc p2 (hi.down (by omega))
  have p4:t.pc.val=hook+4:=nextpc p3 (hi.down (by omega))
  have clean:Frame σ s:=Frame.move σ sm (.inr rfl) _
  have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨s,H⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 7) (.reg 13)) (show 0<5 by decide) atPc rfl rfl
  have e1:WordRAM.Native.Tick C I prog ⟨s,H⟩ (.step ⟨next s,A⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line _ (show 1<5 by decide)]
    have v:=Do.capture (C:=C) (I:=I) (σ:=s) (H:=H) .inner (.reg 14)
    have h:labelAt s (.reg 14)=g:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans parent
    rw [h] at v
    exact v
  have e2:WordRAM.Native.Tick C I prog ⟨next s,A⟩ (.step ⟨next (next s),B⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p2,L.line _ (show 2<5 by decide)]
    have v:=Do.capture (C:=C) (I:=I) (σ:=next s) (H:=A) .labels (.reg 15)
    have h:labelAt (next s) (.reg 15)=grand u:=(clean.keep _ large (by decide) (by decide)).trans count
    rw [h] at v
    exact v
  have e3:WordRAM.Native.Tick C I prog ⟨next (next s),B⟩ (.step ⟨t,D⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p3,L.line _ (show 3<5 by decide)]
    exact Do.lit .blocks fit
  have e4:WordRAM.Native.Tick C I prog ⟨t,D⟩ (.step ⟨go t pc,D⟩) 1:=
    L.issue (i:=4) (op:=.jump pc) (show 4<5 by decide) p4 rfl rfl
  have readG:atReg A.env .inner g:=by simp [A,atReg,WordRAM.bind,decode (nat_fits sg)]
  have readN:atReg B.env .labels (grand u):=by simp [B,atReg,WordRAM.bind,decode (nat_fits sn)]
  have read3:atReg D.env .blocks (3:Nat):=by simp [D,atReg,WordRAM.bind,decode fit]
  exact ⟨go t pc,D,.more e0 (.more e1 (.more e2 (.more e3 (.one e4)))),idx_eq fin,
    (set_ok (σ:=σ) (i:=7) (inside σ 13)).trans root,
    ⟨e.store,preserve (H:=H) e.preserved (large.down (by decide)) layout,e.slot,readG,readN,
      e.one,e.args.terms,read3,e.minus,large.down (by decide)⟩,
    ⟨clean.keep,clean.data,clean.out⟩⟩


variable {cursor worker:Nat}

structure Host (b start worker hook pc stop:Nat) (prog:List Code) : Prop where
  sorting:Agenda.Program b start hook worker prog
  bridge:Lines b hook (link pc) prog
  find:Lines b pc (code pc stop) prog
  endok:Small b stop

structure ReadyDeck (σ:State b f) (start cursor p q base g n d:Nat) (name:Nat→Nat)
    (xs:List Nat) : Prop where
  prepare:Agenda.Tape σ start cursor (Agenda.agenda d p q xs.length)
  region:Agenda.Area b (cursor+(Agenda.agenda d p q xs.length).length) p q xs.length
  fresh:Loaded σ (Agenda.seed d p q) name xs
  directory:Data σ base (tree d q xs.length base)
  root:15<base
  disjoint:base+(tree d q xs.length base).length≤p ∧ base+(tree d q xs.length base).length≤q
  empty:index σ 2=0
  row:index σ 13=base
  parent:index σ 14=g
  count:index σ 15=n

theorem ReadyDeck.after (h:ReadyDeck σ start cursor p q base g n d name xs)
    (e:Agenda.Frame σ τ p q xs.length) :
    Data τ base (tree d q xs.length base) ∧ index τ 2=0 ∧ index τ 13=base ∧
      index τ 14=g ∧ index τ 15=n := by
  obtain ⟨a,z⟩:=h.disjoint
  have lo:=h.root
  have large:=h.directory.hi
  refine ⟨⟨h.directory.lo,large,?_⟩,?_,?_,?_,?_⟩
  · intro i v hit
    have lt:i<(tree d q xs.length base).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [e.keep _ (large.down (by omega)) (by omega) (by omega) (by omega)]
    exact h.directory.cells _ _ hit
  all_goals
    rw [e.keep _ (large.down (by omega)) (by omega) (by omega) (by omega)]
  · exact h.empty
  · exact h.row
  · exact h.parent
  · exact h.count

theorem compose (e:Agenda.Frame σ τ p q n) {s:State b f} (m:Frame τ s) :
    Agenda.Frame σ s p q n :=
  ⟨fun _ h z a b=>(m.keep _ h (by omega) (by omega)).trans (e.keep _ h z a b),
    m.data.trans e.data,m.out.trans e.out⟩

open PortChart.Exit.Doorway (Sites)

def fee (G r w d n:Nat) :=
  Agenda.sortCharge r w d n + 14 + d*(18+96*G)

theorem release (L:Host b start worker hook pc stop prog)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (size:(chosen x j).length≤2^d)
    (deck:ReadyDeck σ start cursor p q base g (grand u) d name (chosen x j))
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (layout:Layout sc u x k j H.aux mapping r w c g) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Agenda.Frame σ τ p q (chosen x j).length ∧
      cost≤fee (grand u) r w d (chosen x j).length := by
  obtain ⟨s,X,cost,run,atHook,loaded,state,post,pay⟩:=
    Agenda.ordered (C:=C) (I:=I) L.sorting src d deck.prepare deck.region eq deck.fresh size
      (fun _ e=>e)
  obtain ⟨data,z,row,parent,n⟩:=deck.after post
  have large:Small b 15:=data.hi.down (by have:=deck.root;omega)
  obtain ⟨t,A,mid,atB,h7,ready,clean⟩:=
    link_run (C:=C) (I:=I) L.bridge atHook (L.find.cap.down (by omega)) state layout large row parent n
  have zero:index t 2=0:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans z
  have lo:7<q:=by have:=deck.root;have:=deck.disjoint.2;omega
  have high:=deck.region.hi
  have len:=(orderBy (key (grand u) tag) d (chosen x j) size).1.length_eq
  obtain ⟨τ,Y,bill,last,atStop,h6,close,final,paid⟩:=
    selected_port (C:=C) (I:=I) L.find atB L.endok pre axis sites child sel off ready src d size
      (data.survives clean) h7 zero lo high (kept lo (by rw [len];exact high) loaded clean)
  exact ⟨τ,Y,_,(run.append mid).append last,atStop,h6,close,compose post (clean.trans final),
    by unfold fee;omega⟩

#print axioms release

#print axioms link_run
end Foreign.Exact.Bisect
end WordAudit
-- WordAuditBindSweepWin.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Notify
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

def entry (x:Sheet F P) (k:Nat) := x.pre.line.desk.s.entry (x.book.stalk k)

def pairBit : Expr :=
  .mul (.load .label (.reg .ti) (.reg .blk) (.reg .dig))
       (.load .coeff (.reg .ti) (.reg .blk) (.reg .inner))

def review : Expr :=
  .fold .ti .hit (.add (.reg .labels) (.reg .labels))
    (.test pairBit (.reg .hit) (.reg .scale))

def direct : Expr := .load .label (.reg .outer) (.reg .seen) (.reg .dig)

structure Panel (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (h:Mem b) (c g e:Nat) : Prop where
  child:∀i<2*grand u,WordRAM.get h .label i 4 c=bit (x.book.sets j i)
  real:∀i<2*grand u,WordRAM.get h .coeff i 4 g=bit (decide (i∈bitReal sc u x.pre.line x.book k))
  gate:WordRAM.get h .label e 5 c=bit (x.book.sets j (entry x k))
  size:Small b (2*grand u)

structure CursorRegs (ρ:Env b) (n c g e:Nat) : Prop where
  one:atReg ρ .scale (1:Nat)
  child:atReg ρ .dig c
  count:atReg ρ .labels n
  parent:atReg ρ .inner g
  gate:atReg ρ .outer e
  four:atReg ρ .blk (4:Nat)
  five:atReg ρ .seen (5:Nat)

variable {e:Nat}

theorem reveals (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (p:Panel sc u x k j mem c g e) (s:CursorRegs ρ (grand u) c g e) :
    Eval mem ρ review (bit (revealed sc u x k j)) (6+28*grand u) ∧
    Eval mem ρ direct (bit (x.book.sets j (entry x k))) 4 := by
  constructor
  · let A:=bitReal sc u x.pre.line x.book k
    let test:=fun i=>x.book.sets j i && decide (i∈A)
    let on:=fun n=>(List.range n).any test
    have ev (n:Nat) (lt:n<2*grand u) (z:Int) :
        Eval mem (bind2 ρ .ti .hit n z) pairBit (bit (test n)) 9 :=by
      have ix:atReg (bind2 ρ .ti .hit n z) .ti n:=
        counter (p.size.down (by omega)) (by decide)
      have four:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.four (by decide) (by decide)
      have child:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.child (by decide) (by decide)
      have parent:=saved (i:=.ti) (j:=.hit) (t:=n) (v:=z) s.parent (by decide) (by decide)
      have f:Fits b (bit (test n)):=by
        unfold bit;split
        · exact s.one.fit
        exact fits_zero
      have convert:bit (test n)=WordRAM.get mem .label n 4 c*WordRAM.get mem .coeff n 4 g:=by
        rw [p.child _ lt,p.real _ lt]
        unfold test A
        cases x.book.sets j n <;> simp [bit]
      rw [convert] at f ⊢
      exact .mul (.load (var_read ix) (var_read four) (var_read child))
        (.load (var_read ix) (var_read four) (var_read parent)) f
    have run (n:Nat) (le:n≤2*grand u) : Iter mem ρ .ti .hit
        (.test pairBit (.reg .hit) (.reg .scale)) n (bit (on n)) (1+14*n) :=by
      induction n with
      | zero=>exact .start
      | succ n ih=>
        have fit:Fits b (bit (on n)):=by unfold bit;split;exact s.one.fit;exact fits_zero
        have item:=ev n le (bit (on n))
        have source:=ih (by omega)
        rw [show 1+14*(n+1)=1+14*n+11+3 by omega]
        refine .step source (p.size.down (by omega)) fit ?_
        have next:on (n+1)=(on n || test n):=by simp [on,List.range_succ]
        rw [next]
        cases hit:test n with
        | false=>
          rw [hit] at item
          rw [Bool.or_false]
          exact .yes item (var_read (accumulator fit))
        | true=>
          rw [hit] at item
          rw [Bool.or_true]
          exact .no item (by decide) (var_read (saved s.one (by decide) (by decide)))
    have h:on (2*grand u)=revealed sc u x k j:=by
      have core:=PortEpoch.Physical.Sparse.doorBits pre.state.toRoundInvariant sites.mem sites.pay
      apply Bool.eq_iff_iff.mpr
      simp only [on,test,A,revealed,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨i,_,ok,mem⟩=>⟨i,mem,ok⟩,fun ⟨i,mem,ok⟩=>⟨i,((core.plain i).mp mem).2,ok,mem⟩⟩
    have cnt:Eval mem ρ (.add (.reg .labels) (.reg .labels)) ((2*grand u:Nat):Int) 3:=by
      have small:=nat_fits p.size
      rw [Nat.two_mul,Int.natCast_add] at small ⊢
      exact .add (var_read s.count) (var_read s.count) small
    rw [←h,show 6+28*grand u=3+(1+14*(2*grand u))+2 by omega]
    exact .fold cnt (run _ (Nat.le_refl _))
  rw [←p.gate]
  exact .load (var_read s.gate) (var_read s.five) (var_read s.child)

#print axioms reveals
end Foreign.Exact.Notify
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Notify
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

def route (start stop miss:Nat) : List Code := [
  .lit .blk 4,.lit .seen 5,
  .capture .inner (.reg 14),.capture .labels (.reg 15),.capture .outer (.reg 16),
  .branch .zero review miss,.branch .zero direct start,
  .ordinary (.mov (.reg 6) (.reg 16)),.ordinary (.jump stop)]

def mark (H:File b) (reg:Reg) (z:Int) := {H with env:=WordRAM.bind H.env reg z}

def staged (H:File b) (g n e:Nat) :=
  mark (mark (mark (mark (mark H .blk 4) .seen 5) .inner g) .labels n) .outer e

theorem prime (L:Lines b pc (route start stop miss) prog) (atPc:σ.pc.val=pc)
    (small:Small b 16) (parent:index σ 14=g) (count:index σ 15=n) (entryAt:index σ 16=e)
    (eq:Equipped x j H name tag mapping c top m r w n V H.aux) :
    let Y:=staged H g n e
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+5),Y⟩) 11 ∧
    Equipped x j Y name tag mapping c top m r w n V Y.aux ∧ CursorRegs Y.env n c g e := by
  intro Y
  have lim:Small b (pc+9):=L.cap
  have f4:Fits b (4:Int):=nat_fits (small.down (by decide : 4≤16))
  have f5:Fits b (5:Int):=nat_fits (small.down (by decide : 5≤16))
  have sg:Small b g:=by rw [←parent];exact inside σ 14
  have sn:Small b n:=by rw [←count];exact inside σ 15
  have se:Small b e:=by rw [←entryAt];exact inside σ 16
  let A:=mark H .blk 4
  let B:=mark A .seen 5
  let T:=mark B .inner g
  let U:=mark T .labels n
  let s:=next σ
  let t:=next s
  let v:=next t
  let w₀:=next v
  have p1:s.pc.val=pc+1:=nextpc atPc (lim.down (by omega))
  have p2:t.pc.val=pc+2:=nextpc p1 (lim.down (by omega))
  have p3:v.pc.val=pc+3:=nextpc p2 (lim.down (by omega))
  have p4:w₀.pc.val=pc+4:=nextpc p3 (lim.down (by omega))
  have p5:(next w₀).pc.val=pc+5:=nextpc p4 (lim.down (by omega))
  have a0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨s,A⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    have eq:=L.line 0 (show 0<9 by decide)
    rw [Nat.add_zero] at eq
    rw [atPc,eq]
    exact Do.lit .blk f4
  have a1:WordRAM.Native.Tick C I prog ⟨s,A⟩ (.step ⟨t,B⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line 1 (show 1<9 by decide)]
    exact Do.lit .seen f5
  have a2:WordRAM.Native.Tick C I prog ⟨t,B⟩ (.step ⟨v,T⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p2,L.line 2 (show 2<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=t) (H:=B) .inner (.reg 14)
    rw [show labelAt t (.reg 14)=g from parent] at a
    exact a
  have a3:WordRAM.Native.Tick C I prog ⟨v,T⟩ (.step ⟨w₀,U⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p3,L.line 3 (show 3<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=v) (H:=T) .labels (.reg 15)
    rw [show labelAt v (.reg 15)=n from count] at a
    exact a
  have a4:WordRAM.Native.Tick C I prog ⟨w₀,U⟩ (.step ⟨go σ (pc+5),Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p4,L.line 4 (show 4<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=w₀) (H:=U) .outer (.reg 16)
    rw [show labelAt w₀ (.reg 16)=e from entryAt] at a
    rw [←show next w₀=go σ (pc+5) from stepEq p5 rfl rfl rfl]
    exact a
  have g₀:atReg T.env .inner g:=by simp [T,mark,atReg,WordRAM.bind,decode (nat_fits sg)]
  have n₀:atReg U.env .labels n:=by simp [U,mark,atReg,WordRAM.bind,decode (nat_fits sn)]
  have e₀:atReg Y.env .outer e:=by simp [Y,staged,mark,atReg,WordRAM.bind,decode (nat_fits se)]
  have four:atReg A.env .blk (4:Nat):=by simp [A,mark,atReg,WordRAM.bind,decode f4]
  have five:atReg B.env .seen (5:Nat):=by simp [B,mark,atReg,WordRAM.bind,decode f5]
  exact ⟨.more a0 (.more a1 (.more a2 (.more a3 (.one a4)))),
    ⟨eq.preserved,eq.store,eq.slot,eq.one,eq.minus,⟨eq.args.terms,eq.args.blocks,eq.args.width⟩,eq.safe⟩,
    ⟨eq.one,eq.slot,n₀,g₀,e₀,four,five⟩⟩


def splitAt (σ:State b f) (start stop miss:Nat) (on gate:Bool) :=
  if on then
    if gate then go (set σ 6 (index σ 16)) stop else go σ start
  else go σ miss

theorem route_run (L:Lines b pc (route start stop miss) prog) (atPc:σ.pc.val=pc)
    (small:Small b 16) (parent:index σ 14=g) (count:index σ 15=grand u) (entryAt:index σ 16=e)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (pre:Ready sc u x.pre) (sites:Sites pre.state k) (p:Panel sc u x k j H.aux c g e) :
    let Y:=staged H g (grand u) e
    ∃cost,Run C I prog ⟨σ,H⟩ (.step ⟨splitAt σ start stop miss (revealed sc u x k j)
      (x.book.sets j (entry x k)),Y⟩) cost ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V Y.aux ∧ cost≤33+28*grand u := by
  intro Y
  obtain ⟨init,kept,regs⟩:=prime (C:=C) (I:=I) L atPc small parent count entryAt eq
  obtain ⟨ev,ev'⟩:=reveals pre sites p regs
  let s:=go σ (pc+5)
  have lim:Small b (pc+9):=L.cap
  have p5:s.pc.val=pc+5:=idx_eq (lim.down (by omega))
  have p6:(next s).pc.val=pc+6:=nextpc p5 (lim.down (by omega))
  have p7:(next (next s)).pc.val=pc+7:=nextpc p6 (lim.down (by omega))
  have step:WordRAM.Native.Tick C I prog ⟨s,Y⟩
      (.step ⟨if revealed sc u x k j then next s else go σ miss,Y⟩) (1+(6+28*grand u)+4):=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p5,L.line _ (show 5<9 by decide)]
    have h:=Do.branch (C:=C) (I:=I) (σ:=s) (H:=Y) (target:=miss) Eval.zero ev
    unfold WordRAM.Native.chosen bit at h
    cases act:revealed sc u x k j <;> rw [act] at h <;> exact h
  have step':WordRAM.Native.Tick C I prog ⟨next s,Y⟩
      (.step ⟨if x.book.sets j (entry x k) then next (next s) else go σ start,Y⟩) 9:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p6,L.line _ (show 6<9 by decide)]
    have h:=Do.branch (C:=C) (I:=I) (σ:=next s) (H:=Y) (target:=start) Eval.zero ev'
    unfold WordRAM.Native.chosen bit at h
    cases act:x.book.sets j (entry x k) <;> rw [act] at h <;> exact h
  let t:=set (next (next s)) 6 (index σ 16)
  have p8:t.pc.val=pc+8:=setpc p7 (lim.down (by omega))
  have tail:Run C I prog ⟨next (next s),Y⟩
      (.step ⟨go (set σ 6 (index σ 16)) stop,Y⟩) 2:=
    .more (L.issue (i:=7) (op:=.mov (.reg 6) (.reg 16)) (τ:=t)
      (show 7<9 by decide) p7 rfl rfl)
      (.one (L.issue (i:=8) (op:=.jump stop) (show 8<9 by decide) p8 rfl rfl))
  unfold splitAt
  split
  next yes =>
    rw [ite_eq_left yes] at step
    split
    next gate =>
      rw [ite_eq_left gate] at step'
      exact ⟨_,init.append (.more step (.more step' tail)),kept,by omega⟩
    next gate =>
      rw [ite_eq_right gate] at step'
      exact ⟨_,init.append (.more step (.one step')),kept,by omega⟩
  next no =>
    rw [ite_eq_right no] at step
    exact ⟨_,init.append (.one step),kept,by omega⟩

#print axioms route_run

#print axioms prime
end Foreign.Exact.Notify
end WordAudit

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Notify
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

def moduleAt (pc stop miss:Nat) :=
  route (pc+9) stop miss ++
  (Agenda.reader (pc+36) (pc+21) ++
  (Merge.code (pc+21) (pc+9) ++ (Bisect.link (pc+41) ++ Bisect.code (pc+41) stop)))

theorem module_size (pc stop miss:Nat) : (moduleAt pc stop miss).length=51:=rfl

theorem segments {A B:List Code} (L:Lines b pc (A++B) prog) :
    Lines b pc A prog ∧ Lines b (pc+A.length) B prog := by
  have large:=L.cap
  rw [List.length_append] at large
  refine ⟨⟨large.down (by omega),?_⟩,⟨large.down (by omega),?_⟩⟩
  · intro i hi
    rw [L.line _ (by rw [List.length_append];omega)]
    simp [List.getD,List.getElem?_append_left hi]
  intro i hi
  rw [Nat.add_assoc,L.line _ (by rw [List.length_append];omega)]
  simp [List.getD,List.getElem?_append_right (show A.length≤A.length+i by omega)]

theorem assembly (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) :
    Lines b pc (route (pc+9) stop miss) prog ∧
    Bisect.Host b (pc+9) (pc+21) (pc+36) (pc+41) stop prog := by
  unfold moduleAt at L
  obtain ⟨first,tail⟩:=segments L
  obtain ⟨read,tail⟩:=segments tail
  obtain ⟨merge,tail⟩:=segments tail
  obtain ⟨bridge,seek⟩:=segments tail
  have lim:Small b (pc+51):=L.cap
  exact ⟨first,⟨read,merge,lim.down (by omega)⟩,bridge,seek,finish⟩

/-- Resident data and shape-only tables at module entry. -/
structure AtDoor (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (σ:State b f)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w pc cursor p q base d:Nat) (V:Store) : Prop where
  init:σ.pc.val=pc
  large:Small b 16
  entryAt:index σ 16=name (entry x k)
  deck:Bisect.ReadyDeck (go σ (pc+9)) (pc+9) cursor p q base g (grand u) d name (chosen x j)
  eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux
  masks:Layout sc u x k j H.aux mapping r w c g
  active:Panel sc u x k j H.aux c g (name (entry x k))

def Answer (τ:State b f) (stop miss:Nat) (answer:Option Nat) :=
  match answer with
  | none=>τ.pc.val=miss
  | some i=>τ.pc.val=stop ∧ index τ 6=i

def price (G r w d n:Nat) := 33+28*G+Bisect.fee G r w d n

theorem process (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) (absent:Small b miss)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (src:Bids (grand u) sc x δ j tag) (size:(chosen x j).length≤2^d)
    (state:AtDoor sc u x k j σ H name tag mapping c g top m r w pc cursor p q base d V) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q (chosen x j).length ∧
      cost≤price (grand u) r w d (chosen x j).length := by
  obtain ⟨initial,rest⟩:=assembly L finish
  have parent:index σ 14=g:=state.deck.parent
  have count:index σ 15=grand u:=state.deck.count
  obtain ⟨cost,run,e,fee⟩:=route_run (C:=C) (I:=I) initial state.init state.large
    parent count state.entryAt state.eq pre sites state.active
  have act:=activate pre sites child
  unfold splitAt at run
  unfold price
  by_cases hit:grand u+j∈(qtile u x k).units
  · rw [ite_eq_left hit]
    rw [ite_eq_left (act.mpr hit)] at run
    by_cases gate:x.book.sets j (entry x k)=true
    · rw [ite_eq_left gate] at run
      have winner:entry x k=(qtile u x k).port (grand u+j):=by
        apply (sites.choose (δ:=δ) child hit).mp
        unfold Doorway.opens
        exact (ite_eq_left gate).mpr rfl
      have output:index (set σ 6 (index σ 16)) 6=name ((qtile u x k).port (grand u+j)):=by
        rw [set_ok (inside σ 16),state.entryAt,winner]
      have clean:=Bisect.Frame.move σ (state.large.down (by decide : 6≤16)) (.inl rfl) (index σ 16)
      refine ⟨_,_,_,run,⟨idx_eq finish,output⟩,⟨?_,clean.data,clean.out⟩,by omega⟩
      intro i si scratch _ _
      exact clean.keep _ si (by omega) (by omega)
    rw [ite_eq_right gate] at run
    obtain ⟨τ,Y,t,go',pc',out,_,frame,cap⟩:=
      Bisect.release (C:=C) (I:=I) rest pre axis sites child hit (Bool.eq_false_iff.mpr gate) src
        size state.deck e state.masks
    exact ⟨τ,Y,_,run.append go',⟨pc',out⟩,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rw [ite_eq_right hit]
  rw [ite_eq_right (fun h=>hit (act.mp h))] at run
  exact ⟨_,_,_,run,idx_eq absent,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,by omega⟩


/-- The actual Rotor event supplies the child, release witness and source
digits. The RAM premise describes physical storage, not an oracle call. -/
theorem on_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (moduleAt pc stop miss) prog)
    (finish:Small b stop) (absent:Small b miss) :
    ∃ k δ,t.key=some (k,δ) ∧ (∃tag,Bids (grand u) sc x δ j tag) ∧
      ∀tag,Bids (grand u) sc x δ j tag→
      AtDoor sc u x k j σ H name tag mapping c g top m r w pc cursor p q base
        (depth (6*grand u)) V→
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (chosen x j).length ∧
        cost≤price (grand u) r w (depth (6*grand u)) (chosen x j).length := by
  obtain ⟨_,active⟩:=track
  have size:(chosen x j).length≤6*grand u:=
    Nat.le_trans (List.length_filter_le _ _) (a.state.bounded active).2
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    let pre:=a.before closed
    refine ⟨_,δ,rfl,relative pre child.key δ,?_⟩
    intro tag src state
    exact process L finish absent pre trail.structural.2.2.2.1 sites child src
      (Nat.le_trans size room) state
  | _ => contradiction

#print axioms on_issue

#print axioms assembly
#print axioms process
end Foreign.Exact.Notify
end WordAudit
-- WordAuditBindPage.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

/-- Complete axis membership and route bits. Neither bit is weighted
or specific to this child inspection; the tip is handled separately. -/
structure Page (x:Sheet F P) (name:Nat→Nat) (top j c:Nat) (h:Mem b) : Prop where
  fits:WordOrbit.Address.Fits x name top
  small:Small b top
  head:x.book.tip j∈axes x
  tip:WordRAM.get h .label c 2 1=name (x.book.tip j)
  member:∀i∈axes x,WordRAM.get h .label (name i) 5 c=bit (x.book.sets j i)
  route:∀i∈axes x,WordRAM.get h .coeff (name i) 5 c=bit (decide (i∈x.routes j))

structure Regs (ρ:Env b) (c:Nat) : Prop where
  child:atReg ρ .dig c
  one:atReg ρ .scale (1:Nat)
  two:atReg ρ .terms (2:Nat)
  five:atReg ρ .seen (5:Nat)
  minus:atReg ρ .old (-1)

def checkTip : Expr :=
  .add (.reg .outer) (.mul (.reg .old) (.load .label (.reg .dig) (.reg .terms) (.reg .scale)))

def check : Expr :=
  .mul (.load .label (.reg .outer) (.reg .seen) (.reg .dig))
    (.test checkTip (.reg .scale) (.load .coeff (.reg .outer) (.reg .seen) (.reg .dig)))

def active (x:Sheet F P) (j i:Nat) := x.book.sets j i && decide (i=x.book.tip j ∨ i∈x.routes j)

theorem reads (h:Page x name top j c mem) (s:Regs ρ c) (live:i∈axes x)
    (present:atReg ρ .outer (name i)) :
    ∃t,Eval mem ρ check (bit (active x j i)) t ∧ t≤18 := by
  let tip:=x.book.tip j
  have si:Small b (name i):=h.small.down (Nat.le_of_lt (h.fits.lt _ live))
  have st:Small b (name tip):=h.small.down (Nat.le_of_lt (h.fits.lt _ h.head))
  have anchor:Eval mem ρ (.load .label (.reg .dig) (.reg .terms) (.reg .scale)) (name tip) 4:=by
    unfold tip
    rw [←h.tip]
    exact .load (var_read s.child) (var_read s.two) (var_read s.one)
  have dv:Eval mem ρ checkTip ((name i:Int) + -1*name tip) 8:=
    .add (var_read present) (.mul (var_read s.minus) anchor (by unfold Fits;unfold Small at st;omega))
      (by unfold Fits;unfold Small at si st;omega)
  have first:Eval mem ρ (.load .label (.reg .outer) (.reg .seen) (.reg .dig))
      (bit (x.book.sets j i)) 4:=by
    rw [←h.member _ live]
    exact .load (var_read present) (var_read s.five) (var_read s.child)
  have other:Eval mem ρ (.load .coeff (.reg .outer) (.reg .seen) (.reg .dig))
      (bit (decide (i∈x.routes j))) 4:=by
    rw [←h.route _ live]
    exact .load (var_read present) (var_read s.five) (var_read s.child)
  have ok:Fits b (bit (active x j i)):=by unfold bit;split;exact s.one.fit;exact fits_zero
  by_cases eq:i=x.book.tip j
  · have z:(name i:Int) + -1*name tip=0:=by unfold tip;rw [eq];omega
    rw [z] at dv
    have t:bit (active x j i)=bit (x.book.sets j i)*(1:Nat):=by simp [active,eq]
    rw [t] at ok ⊢
    exact ⟨_,.mul first (.yes dv (var_read s.one)) ok,by decide⟩
  have ne:name i≠name tip:=fun e=>eq (h.fits.inj _ live _ h.head e)
  have nz:(name i:Int)+ -1*name tip≠0:=by omega
  have t:bit (active x j i)=bit (x.book.sets j i)*bit (decide (i∈x.routes j)):=by
    cases e:x.book.sets j i <;> simp [bit,active,eq,e]
  rw [t] at ok ⊢
  exact ⟨_,.mul first (.no dv nz other) ok,by decide⟩

def loop (pc stop:Nat) : List Code :=
  [.ordinary (.le (.reg 9) (.reg 6) stop),
    .capture .outer (.ptr 6),.branch .zero check (pc+7)] ++
  Merge.store 6 pc ++ [.ordinary (.inc (.reg 6) (.reg 6)),.ordinary (.jump pc)]

def selectAt (H:File b) (i:Nat) := {H with env:=WordRAM.bind H.env .outer i}

theorem judge (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc)
    (h:Page x name top j c H.aux) (s:Regs H.env c) (live:i∈axes x)
    (more:index σ 6<index σ 9) (li:labelAt σ (.ptr 6)=name i) :
    ∃cost,Run C I prog ⟨σ,H⟩
      (.step ⟨go σ (if active x j i then pc+3 else pc+7),selectAt H (name i)⟩) cost ∧
      cost≤27 := by
  have cap:Small b (pc+9):=L.cap
  let Y:=selectAt H (name i)
  have si:Small b (name i):=h.small.down (Nat.le_of_lt (h.fits.lt _ live))
  have keep:Regs Y.env c:=⟨s.child,s.one,s.two,s.five,s.minus⟩
  have row:atReg Y.env .outer (name i):=by simp [Y,selectAt,atReg,WordRAM.bind,decode (nat_fits si)]
  obtain ⟨n,ev,fee⟩:=reads h keep live row
  let a:=next σ
  let t:=next a
  have p1:a.pc.val=pc+1:=nextpc atPc (cap.down (by omega))
  have p2:t.pc.val=pc+2:=nextpc p1 (cap.down (by omega))
  have p3:(next t).pc.val=pc+3:=nextpc p2 (cap.down (by omega))
  have a0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨a,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) stop) (show 0<9 by decide) atPc rfl ?_
    change Next.step (if index σ 9≤index σ 6 then _ else _)=_
    rw [ite_eq_right (Nat.not_le_of_gt more)]
  have a1:WordRAM.Native.Tick C I prog ⟨a,H⟩ (.step ⟨t,Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line _ (show 1<9 by decide)]
    have b:=Do.capture (C:=C) (I:=I) (σ:=a) (H:=H) .outer (.ptr 6)
    rw [show labelAt a (.ptr 6)=name i from li] at b
    exact b
  refine ⟨_,.more a0 (.more a1 (.one (p:=1+n+4) ?_)),by omega⟩
  unfold WordRAM.Native.Tick WordRAM.Native.fetch
  rw [p2,L.line _ (show 2<9 by decide)]
  have act:=Do.branch (C:=C) (I:=I) (σ:=t) (H:=Y) (target:=pc+7) Eval.zero ev
  have anchor:next t=go σ (pc+3):=stepEq p3 rfl rfl rfl
  unfold WordRAM.Native.chosen bit at act
  rw [anchor] at act
  cases e:active x j i <;> rw [e] at act <;> exact act


theorem store_ready (L:Lines b pc (loop pc stop) prog)
    (cap:10<index σ 8) :
    Run C I prog ⟨go σ (pc+3),H⟩ (.step ⟨pushed σ 6 pc,H⟩) 4 := by
  have lim:Small b (pc+9):=L.cap
  have sub:Lines b (pc+3) (Merge.store 6 pc) prog:=by
    constructor
    · exact lim.down (show pc+3+4≤pc+9 by omega)
    intro i hi
    change i<4 at hi
    rw [Nat.add_assoc,L.line _ (show 3+i<9 by omega)]
    have a:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
    rcases a with rfl|rfl|rfl|rfl <;> rfl
  have start:(go σ (pc+3)).pc.val=pc+3:=idx_eq (lim.down (by omega))
  have run:=write_run (C:=C) (I:=I) (H:=H) (σ:=go σ (pc+3)) sub start cap (.inl rfl)
  have eq:pushed (go σ (pc+3)) 6 pc=pushed σ 6 pc:=rfl
  rw [eq] at run
  exact run

def omitOne (σ:State b f) (pc:Nat) := go (set σ 6 (index σ 6+1)) pc

theorem omit_ready (L:Lines b pc (loop pc stop) prog) :
    Run C I prog ⟨go σ (pc+7),H⟩ (.step ⟨omitOne σ pc,H⟩) 2 := by
  have lim:Small b (pc+9):=L.cap
  let a:=go σ (pc+7)
  let t:=set a 6 (index σ 6+1)
  have p7:a.pc.val=pc+7:=idx_eq (lim.down (by omega))
  have p8:t.pc.val=pc+8:=setpc p7 (lim.down (by omega))
  have eq:omitOne σ pc=go t pc:=rfl
  rw [eq]
  exact .more (L.issue (i:=7) (op:=.inc (.reg 6) (.reg 6)) (τ:=t)
      (show 7<9 by decide) p7 rfl rfl)
      (.one (L.issue (i:=8) (op:=.jump pc) (show 8<9 by decide) p8 rfl rfl))

structure StableFile (H Y:File b) : Prop where
  main:Y.main=H.main
  aux:Y.aux=H.aux
  survives:∀r,r≠.outer→Y.env r=H.env r

theorem StableFile.thenSelect {Y:File b} {i:Nat} (v:StableFile (selectAt H i) Y) :
    StableFile H Y:=by
  refine ⟨v.main,v.aux,fun r ne=>?_⟩
  rw [v.survives r ne]
  simp only [selectAt,WordRAM.bind,ite_eq_right ne]

#print axioms judge
end Foreign.Exact.Select
end WordAudit
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

theorem shrink (q:Deck σ 6 name (i::xs) (xs.length+1)) :
    Deck (omitOne σ pc) 6 name xs xs.length := by
  have low:=q.base
  have s:=q.stop
  rw [List.length_cons] at s
  rw [show 6+3=9 by rfl] at s
  have split:=q.guard
  rw [List.length_cons] at split
  have room:=q.small
  have sm:Small b 6:=room.down (by omega)
  have head:index (omitOne σ pc) 6=index σ 6+1:=set_ok room
  have same (j:Nat) (sj:Small b j) (ne:j≠6) : index (omitOne σ pc) j=index σ j:=
    Probe.set_index sj sm ne
  have stop:=same 9 (room.down (by omega)) (by decide)
  have dest:=same 8 (room.down (by omega)) (by decide)
  refine ⟨by rw [head];omega,by rw [head,stop];omega,by rw [head,dest];omega,?_⟩
  intro d j hit
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [head,show index σ 6+1+d=index σ 6+(d+1) by omega,
    same _ ((inside σ 9).down (by omega)) (by omega)]
  exact q.contents (d+1) j hit

theorem skipDone (low:10<index σ 6) (done:Done (omitOne σ pc) τ stop d name xs) :
    Done σ τ stop d name xs := by
  have small:Small b 6:=(inside σ 6).down (by omega)
  have same:index (omitOne σ pc) 8=index σ 8:=
    Probe.set_index ((inside σ 6).down (by omega)) small (by decide)
  refine ⟨done.endPC,by rw [←same];exact done.output,by rw [←same];exact done.consumed,
    ?_,done.matrix,done.result⟩
  intro i si s r t off
  exact (done.keep i si s r t (by rw [same];exact off)).trans
    (Probe.set_index si small s)

theorem prepare (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (h:Page x name top j c H.aux) (s:Regs H.env c)
    (resident:Deck σ 6 name xs xs.length) (sub:xs⊆axes x)
    (lo:10<index σ 8) (hi:Small b (index σ 8+xs.length)) :
    let ys:=xs.filter (active x j)
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Done σ τ stop ys.length name ys ∧ StableFile H Y ∧ cost≤31*xs.length+1 := by
  intro ys
  have cap:Small b (pc+9):=L.cap
  induction xs generalizing σ H with
  | nil=>
    have over:index σ 9≤index σ 6:=by have:=resident.stop; simp at this;omega
    have fin:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨go σ stop,H⟩) 1:=by
      refine L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) stop) (show 0<9 by decide) atPc rfl ?_
      change Next.step (if index σ 9≤index σ 6 then _ else _)=_
      rw [ite_eq_left over]
    exact ⟨_,_,_,.one fin,⟨idx_eq finish,by simp [Loaded,ys],rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      ⟨rfl,rfl,fun _ _=>rfl⟩,by decide⟩
  | cons i xs ih=>
    have lt:index σ 6<index σ 9:=by have:=resident.stop;rw [List.length_cons,show 6+3=9 by rfl] at this;omega
    have tail:xs⊆axes x:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    obtain ⟨cost,run,fee⟩:=judge (C:=C) (I:=I) L atPc h s (sub List.mem_cons_self) lt resident.head
    let Y:=selectAt H (name i)
    have after:Regs Y.env c:=⟨s.child,s.one,s.two,s.five,s.minus⟩
    rw [List.length_cons] at hi ⊢
    unfold ys
    rw [List.filter_cons]
    split
    next keep =>
      rw [ite_eq_left keep] at run
      have first:=store_ready (C:=C) (I:=I) (H:=Y) L lo
      have p:=written (pc:=pc) (cap.down (by omega)) lo (.inl rfl) resident.small
        (hi.down (by omega)) resident.head
      have next:=resident.advance (d:=xs.length) (ys:=xs) (.inl rfl) p lo rfl rfl
      have grew:=p.moved
      obtain ⟨τ,Z,t,rest,done,stable,pay⟩:=
        ih (H:=Y) p.head h after next tail (by omega) (hi.down (by omega))
      rw [List.length_cons]
      exact ⟨τ,Z,_,(run.append first).append rest,Done.extend p lo done,stable.thenSelect,by omega⟩
    next no =>
      rw [ite_eq_right no] at run
      have first:=omit_ready (C:=C) (I:=I) (H:=Y) (σ:=σ) L
      have small:Small b 6:=(inside σ 8).down (by omega)
      have same:index (omitOne σ pc) 8=index σ 8:=
        Probe.set_index ((inside σ 8).down (by omega)) small (by decide)
      have atHead:(omitOne σ pc).pc.val=pc:=idx_eq (cap.down (by omega))
      obtain ⟨τ,Z,t,rest,done,stable,pay⟩:=
        ih (H:=Y) atHead h after (shrink resident) tail (by omega) (hi.down (by omega))
      exact ⟨τ,Z,_,(run.append first).append rest,skipDone resident.base done,stable.thenSelect,by omega⟩

#print axioms prepare
end Foreign.Exact.Select
end WordAudit
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}

structure Resident (sc:Scalars P) (u:Input F P) (z x:Sheet F P)
    (buf:Nat→Nat→Int) (k j:Nat) (H:File b) (name:Nat→Nat) (mapping:Coord→Option Nat)
    (c g top r w:Nat) : Prop where
  page:Page x name top j c H.aux
  regs:Regs H.env c
  dims:Call H.env 2 r w
  safe:Room b 2 1 16 w
  paid:∃m V,Directory H.aux x j name (bid z buf (grand u) x j) mapping c top m r w (grand u) V
  masks:Layout sc u x k j H.aux mapping r w c g
  panel:Notify.Panel sc u x k j H.aux c g (name (Notify.entry x k))

theorem Resident.survives (h:Resident sc u z x buf k j H name mapping c g top r w)
    (e:StableFile H Y) : Resident sc u z x buf k j Y name mapping c g top r w := by
  have stay (reg:Reg) (v:Int) (ne:reg≠.outer) (old:atReg H.env reg v) :
      atReg Y.env reg v:=by unfold atReg;rw [e.survives _ ne];exact old
  exact ⟨e.aux.symm ▸ h.page,⟨stay _ _ (by decide) h.regs.child,stay _ _ (by decide) h.regs.one,
    stay _ _ (by decide) h.regs.two,stay _ _ (by decide) h.regs.five,stay _ _ (by decide) h.regs.minus⟩,
    ⟨stay _ _ (by decide) h.dims.terms,stay _ _ (by decide) h.dims.blocks,
     stay _ _ (by decide) h.dims.width⟩,h.safe,by rw [e.aux];exact h.paid,
    e.aux.symm ▸ h.masks,e.aux.symm ▸ h.panel⟩

theorem Resident.equipped (h:Resident sc u z x buf k j H name mapping c g top r w) :
    ∃m V, Equipped x j H name (bid z buf (grand u) x j) mapping c top m r w
      (grand u) V H.aux := by
  obtain ⟨m,V,d⟩:=h.paid
  exact ⟨m,V,Keep.refl _,d,h.regs.child,h.regs.one,h.regs.minus,h.dims,h.safe⟩

/-- Data-only shape of the reader and binary link tables. No index
in the decks is presumed to contain a chosen candidate yet. -/
structure Shape (σ:State b f) (cursor p q base g n d len:Nat) : Prop where
  prepare:Agenda.Raw σ cursor (Agenda.agenda d p q len)
  limit:index σ 12=cursor+(Agenda.agenda d p q len).length
  region:Agenda.Area b (cursor+(Agenda.agenda d p q len).length) p q len
  directory:Bisect.Data σ base (Bisect.tree d q len base)
  root:16<base
  disjoint:base+(Bisect.tree d q len base).length≤p ∧ base+(Bisect.tree d q len base).length≤q
  empty:index σ 2=0
  row:index σ 13=base
  parent:index σ 14=g
  count:index σ 15=n
  dest:index σ 8=Agenda.seed d p q
  pStart:16<p
  qStart:16<q

theorem either (d p q:Nat) : Agenda.seed d p q=p ∨ Agenda.seed d p q=q := by
  induction d generalizing p q with
  | zero=>exact .inr rfl
  | succ d ih=>exact (ih q p).symm

theorem Shape.receive (h:Shape σ cursor p q base g n d xs.length)
    (e:Done σ τ front xs.length name xs) (pcOK:Small b (front+9)) :
    Bisect.ReadyDeck (go τ (front+9)) (front+9) cursor p q base g n d name xs ∧
    index τ 16=index σ 16 := by
  have a:=h.prepare.lo
  have upper:=h.prepare.hi
  have dir:=h.directory
  have hi:=dir.hi
  have root:=h.root
  have large:Small b 16:=hi.down (by omega)
  have hold (i:Nat) (sm:Small b i) (ok:i<6 ∨ 10<i) (low:i<p) (high:i<q) :
      index τ i=index σ i:=by
    have dst:=h.dest
    have choose:=either d p q
    exact e.keep _ sm (by omega) (by omega) (by omega) (by omega)
  have reg (i:Nat) (t:i≤16) (ok:i<6 ∨ 10<i) : index τ i=index σ i :=
    hold i (large.down t) ok (by have:=h.pStart;omega) (by have:=h.qStart;omega)
  refine ⟨⟨⟨⟨a,upper,(reg 11 (by decide) (.inr (by decide))).trans h.prepare.head,?_⟩,
      idx_eq pcOK,(reg 12 (by decide) (.inr (by decide))).trans h.limit⟩,
    h.region,?_,⟨dir.lo,dir.hi,?_⟩,by omega,h.disjoint,
    (reg 2 (by decide) (.inl (by decide))).trans h.empty,
    (reg 13 (by decide) (.inr (by decide))).trans h.row,
    (reg 14 (by decide) (.inr (by decide))).trans h.parent,
    (reg 15 (by decide) (.inr (by decide))).trans h.count⟩,
      reg 16 (by decide) (.inr (by decide))⟩
  · intro i j hit
    have l:i<(Agenda.agenda d p q xs.length).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have left:=h.region.left
    have right:=h.region.right
    exact (hold _ (upper.down (by omega)) (by omega) (by omega) (by omega)).trans (h.prepare.cells _ _ hit)
  · change Loaded τ (Agenda.seed d p q) name xs
    rw [←h.dest]
    exact e.output
  · intro i j hit
    have l:i<(Bisect.tree d q xs.length base).length:=(List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨left,right⟩:=h.disjoint
    exact (hold _ (hi.down (by omega)) (by omega) (by omega) (by omega)).trans (dir.cells _ _ hit)
 


#print axioms Shape.receive
#print axioms Resident.equipped
end Foreign.Exact.Select
end WordAudit
-- WordAuditBindPadded.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Bisect
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

theorem selected_many (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (tape:Data σ base (tree d q xs.length base)) (ptr:index σ 7=base)
    (zero:index σ 2=0) (lo:7<q) (hi:Small b (q+xs.length))
    (cells:Loaded σ q name (sort (compareBy (key (grand u) tag)) d xs).1) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+d*(18+96*grand u) := by
  obtain ⟨mem,same⟩:=digested pre axis sites child sel off src
  obtain ⟨perm,order,_⟩:=orderBy (key (grand u) tag) d xs size
  exact found L atPc fin pre child.key eq src d (by rw [perm.length_eq];exact tape) ptr zero lo
    (by rw [perm.length_eq];exact hi) cells (by rw [perm.length_eq];exact size) (fun ⦃i⦄ mi=>(sameSet i).mp (perm.subset mi)) order
    (perm.mem_iff.mpr ((sameSet _).mpr mem)) same (fun _ a h=>distinguish pre sites child src a mem h)

theorem release_many (L:Host b start worker hook pc stop prog)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (deck:ReadyDeck σ start cursor p q base g (grand u) d name xs)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (layout:Layout sc u x k j H.aux mapping r w c g) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤fee (grand u) r w d xs.length := by
  obtain ⟨s,X,cost,run,atHook,loaded,state,post,pay⟩:=
    Agenda.ordered (C:=C) (I:=I) L.sorting src d deck.prepare deck.region eq deck.fresh size
      (fun i e=>(sameSet i).mp e)
  obtain ⟨data,z,row,parent,n⟩:=deck.after post
  have large:Small b 15:=data.hi.down (by have:=deck.root;omega)
  obtain ⟨t,A,mid,atB,h7,ready,clean⟩:=
    link_run (C:=C) (I:=I) L.bridge atHook (L.find.cap.down (by omega)) state layout large row parent n
  have zero:index t 2=0:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans z
  have lo:7<q:=by have:=deck.root;have:=deck.disjoint.2;omega
  have high:=deck.region.hi
  have len:=(orderBy (key (grand u) tag) d xs size).1.length_eq
  obtain ⟨τ,Y,bill,last,atStop,h6,close,final,paid⟩:=
    selected_many (C:=C) (I:=I) L.find atB L.endok pre axis sites child sel off ready src d sameSet size
      (data.survives clean) h7 zero lo high (kept lo (by rw [len];exact high) loaded clean)
  exact ⟨τ,Y,_,(run.append mid).append last,atStop,h6,close,compose post (clean.trans final),
    by unfold fee;omega⟩


end Foreign.Exact.Bisect
namespace Foreign.Exact.Notify
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

structure Wide (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (σ:State b f)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w pc cursor p q base d:Nat) (V:Store) (xs:List Nat) : Prop where
  init:σ.pc.val=pc
  large:Small b 16
  entryAt:index σ 16=name (entry x k)
  deck:Bisect.ReadyDeck (go σ (pc+9)) (pc+9) cursor p q base g (grand u) d name xs
  eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux
  masks:Layout sc u x k j H.aux mapping r w c g
  active:Panel sc u x k j H.aux c g (name (entry x k))

theorem broadcast (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) (absent:Small b miss)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (state:Wide sc u x k j σ H name tag mapping c g top m r w pc cursor p q base d V xs) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤price (grand u) r w d xs.length := by
  obtain ⟨initial,rest⟩:=assembly L finish
  have parent:index σ 14=g:=state.deck.parent
  have count:index σ 15=grand u:=state.deck.count
  obtain ⟨cost,run,e,fee⟩:=route_run (C:=C) (I:=I) initial state.init state.large
    parent count state.entryAt state.eq pre sites state.active
  have act:=activate pre sites child
  unfold splitAt at run
  unfold price
  by_cases hit:grand u+j∈(qtile u x k).units
  · rw [ite_eq_left hit]
    rw [ite_eq_left (act.mpr hit)] at run
    by_cases gate:x.book.sets j (entry x k)=true
    · rw [ite_eq_left gate] at run
      have winner:entry x k=(qtile u x k).port (grand u+j):=by
        apply (sites.choose (δ:=δ) child hit).mp
        unfold Doorway.opens
        exact (ite_eq_left gate).mpr rfl
      have output:index (set σ 6 (index σ 16)) 6=name ((qtile u x k).port (grand u+j)):=by
        rw [set_ok (inside σ 16),state.entryAt,winner]
      have clean:=Bisect.Frame.move σ (state.large.down (by decide : 6≤16)) (.inl rfl) (index σ 16)
      refine ⟨_,_,_,run,⟨idx_eq finish,output⟩,⟨?_,clean.data,clean.out⟩,by omega⟩
      intro i si scratch _ _
      exact clean.keep _ si (by omega) (by omega)
    rw [ite_eq_right gate] at run
    obtain ⟨τ,Y,t,go',pc',out,_,frame,cap⟩:=
      Bisect.release_many (C:=C) (I:=I) rest pre axis sites child hit (Bool.eq_false_iff.mpr gate) src
        sameSet size state.deck e state.masks
    exact ⟨τ,Y,_,run.append go',⟨pc',out⟩,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rw [ite_eq_right hit]
  rw [ite_eq_right (fun h=>hit (act.mp h))] at run
  exact ⟨_,_,_,run,idx_eq absent,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,by omega⟩



#print axioms broadcast
end Foreign.Exact.Notify
end WordAudit
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


def fill (pc stop:Nat) : List Code :=
  [.ordinary (.le (.reg 22) (.reg 8) stop),
   .ordinary (.mov (.ptr 8) (.ptr 21)),.ordinary (.inc (.reg 8) (.reg 8)),.ordinary (.jump pc)]

def filled (σ:State b f) (pc:Nat) :=
  go (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 (index σ 8+1)) pc

theorem fill_once (L:Lines b pc (fill pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:22<index σ 8) (more:index σ 8<index σ 22) (source:labelAt σ (.ptr 21)=name i) :
    Run C I prog ⟨σ,H⟩ (.step ⟨filled σ pc,H⟩) 4 ∧ Done σ (filled σ pc) pc 1 name [i] := by
  have room:Small b (pc+4):=L.cap
  have hi:Small b (index σ 8+1):=(inside σ 22).down more
  have s8:Small b 8:=hi.down (by omega)
  have write:Small b (labelAt σ (.ptr 21)):=(σ.ix _).isLt
  let a:=next σ
  let u:=si a (.ptr 8) (labelAt a (.ptr 21))
  let v:=set u 8 (index σ 8+1)
  have p1:a.pc.val=pc+1:=nextpc atPc (room.down (by omega))
  have p2:u.pc.val=pc+2:=nextpc p1 (room.down (by omega))
  have p3:v.pc.val=pc+3:=setpc p2 (room.down (by omega))
  have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨a,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 22) (.reg 8) stop) (show 0<4 by decide) atPc rfl ?_
    change Next.step (if index σ 22≤index σ 8 then _ else _)=_
    rw [ite_eq_right (by omega)]
  have e1:WordRAM.Native.Tick C I prog ⟨a,H⟩ (.step ⟨u,H⟩) 1:=
    L.issue (i:=1) (op:=.mov (.ptr 8) (.ptr 21)) (show 1<4 by decide) p1 rfl rfl
  have e2:WordRAM.Native.Tick C I prog ⟨u,H⟩ (.step ⟨v,H⟩) 1:=by
    refine L.issue (i:=2) (op:=.inc (.reg 8) (.reg 8)) (show 2<4 by decide) p2 rfl ?_
    change Next.step (set u 8 (index u 8+1))=Next.step (set u 8 (index σ 8+1))
    have eq:index u 8=index σ 8:=by
      change index (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8=_
      rw [cell s8 write,ite_eq_right (by omega)]
    rw [eq]
  have e3:WordRAM.Native.Tick C I prog ⟨v,H⟩ (.step ⟨filled σ pc,H⟩) 1:=
    L.issue (i:=3) (op:=.jump pc) (show 3<4 by decide) p3 rfl rfl
  refine ⟨.more e0 (.more e1 (.more e2 (.one e3))),idx_eq (room.down (by omega)),
    ?_,set_ok hi,?_,rfl,rfl⟩
  · intro d j hit
    cases d with
    | zero=>
      have same:i=j:=Option.some.inj hit
      subst j
      change index (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 _) (index σ 8)=_
      rw [Probe.set_index (inside σ 8) s8 (by omega),cell (inside σ 8) write,
        ite_eq_left rfl,source]
    | succ=>simp at hit
  intro j sj _ _ nz off
  change index (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 _) j=_
  rw [Probe.set_index sj s8 nz,cell sj write,ite_eq_right (by omega)]

theorem combine {υ:State b f} {mid n':Nat} (lo:10<index σ 8)
    (first:Done σ τ mid xs.length name xs) (second:Done τ υ stop n' name ys)
    (room:Small b (index σ 8+xs.length+n')) :
    Done σ υ stop (xs.length+n') name (xs++ys) := by
  have eq:=first.consumed
  refine ⟨second.endPC,?_,by rw [second.consumed,eq,Nat.add_assoc],?_,
    second.matrix.trans first.matrix, second.result.trans first.result⟩
  · intro j i hit
    by_cases old:j<xs.length
    · rw [List.getElem?_append_left old] at hit
      exact (second.keep _ (room.down (by omega)) (by omega) (by omega) (by omega)
        (by omega)).trans (first.output _ _ hit)
    rw [List.getElem?_append_right (by omega)] at hit
    rw [show index σ 8+j=index τ 8+(j-xs.length) by omega]
    exact second.output _ _ hit
  intro j sj six seven eight off
  exact (second.keep j sj six seven eight (by omega)).trans
    (first.keep j sj six seven eight (by omega))

theorem fill_run (L:Lines b pc (fill pc stop) prog) (atPc:σ.pc.val=pc)
    (dest:Small b stop) (lo:22<index σ 21) (sep:index σ 21<index σ 8)
    (endpt:index σ 22=index σ 8+n) (seed:labelAt σ (.ptr 21)=name i) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (4*n+1) ∧
      Done σ τ stop n name (List.replicate n i) := by
  induction n generalizing σ with
  | zero=>
    have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨go σ stop,H⟩) 1:=by
      refine L.issue (i:=0) (op:=.le (.reg 22) (.reg 8) stop) (show 0<4 by decide) atPc rfl ?_
      change Next.step (if index σ 22≤index σ 8 then _ else _)=_
      rw [ite_eq_left (by omega)]
    exact ⟨_,.one e0,⟨idx_eq dest,by simp [Loaded],rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩⟩
  | succ n ih=>
    obtain ⟨run,done⟩:=fill_once (H:=H) (C:=C) (I:=I) L atPc (by omega) (by omega) seed
    have cap:Small b 22:=(inside σ 21).down (by omega)
    have same:=done.keep 21 (cap.down (by decide)) (by decide) (by decide) (by decide) (by omega)
    have last:=done.keep 22 cap (by decide) (by decide) (by decide) (by omega)
    have ptr:=done.keep _ (inside σ 21) (by omega) (by omega) (by omega) (by omega)
    have next:labelAt (filled σ pc) (.ptr 21)=name i:=by
      rw [value] at seed ⊢
      rw [same,ptr,seed]
    have used:=done.consumed
    obtain ⟨τ,tail,q⟩:=ih done.endPC (by omega) (by omega) (by omega) next
    rw [show 4*(n+1)+1=4+(4*n+1) by omega,List.replicate_succ]
    have both:=combine (σ:=σ) (xs:=[i]) (by omega) done q ((inside σ 22).down
      (by rw [List.length_singleton];omega))
    rw [List.length_singleton,Nat.add_comm 1] at both
    exact ⟨τ,run.append tail,both⟩

theorem promote (L:Lines b pc (fill pc stop) prog) (dest:Small b stop)
    (filtered:Done σ τ pc xs.length name xs) (nonempty:0<xs.length)
    (lo:22<index σ 8) (pos:index σ 21=index σ 8)
    (endpt:index σ 22=index σ 8+n) (bound:xs.length≤n) :
    ∃υ ys cost,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) cost ∧ ys.length=n ∧
      (∀i,i∈ys ↔ i∈xs) ∧ Done σ υ stop ys.length name ys ∧ cost≤4*n+1 := by
  let i:=xs[0]
  have live:i∈xs:=List.getElem_mem nonempty
  have raw:=filtered.output 0 i (List.getElem?_eq_getElem nonempty)
  have lim:=filtered.consumed
  have s22:Small b 22:=(inside σ 8).down (by omega)
  have same:=filtered.keep 21 (s22.down (by decide)) (by decide) (by decide) (by decide) (by omega)
  have hi:=filtered.keep 22 s22 (by decide) (by decide) (by decide) (by omega)
  have seed:labelAt τ (.ptr 21)=name i:=by rw [value,same,pos];exact raw
  obtain ⟨υ,run,next⟩:=fill_run (H:=H) (C:=C) (I:=I) (n:=n-xs.length) L filtered.endPC dest
    (by omega) (by omega) (by omega) seed
  have both:=combine (σ:=σ) (by omega) filtered next ((inside σ 22).down (by omega))
  refine ⟨υ,xs++List.replicate (n-xs.length) i,_,run,?_,?_,?_,by omega⟩
  · rw [List.length_append,List.length_replicate];omega
  · intro j
    rw [List.mem_append,List.mem_replicate]
    exact ⟨fun hit=>hit.elim id (fun h=>by rw [h.2];exact live),.inl⟩
  rw [List.length_append,List.length_replicate]
  exact both

theorem page_live (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (page:Page x name top j c mem) : 0<(chosen x j).length:=by
  have d:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have hit:x.book.tip j∈chosen x j:=by
    apply List.mem_filter.mpr
    have on:x.book.sets j (x.book.tip j)=true:=(d.both mj).1
    exact ⟨page.head,by simp [on]⟩
  exact List.length_pos_of_mem hit

#print axioms page_live
#print axioms promote
#print axioms fill_run
end Foreign.Exact.Select
end WordAudit
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}

def padded (pc stop miss:Nat) :=
  loop pc (pc+9) ++ (fill (pc+9) (pc+13) ++ Notify.moduleAt (pc+13) stop miss)

theorem reusable (L:Lines b pc (padded pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (resident:Resident sc u z x buf k j H name mapping c g top r w)
    (shape:Shape σ cursor p q base g (grand u) d (2^d))
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^d)
    (entry:index σ 16=name (Notify.entry x k))
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z) (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k) (child:Child x.book j k)
    (size:(chosen x j).length≤2^d) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Notify.Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q (2^d) ∧
      cost≤31*(axes x).length+1+(4*(2^d)+1)+Notify.price (grand u) r w d (2^d) := by
  unfold padded at L
  have lim:Small b (pc+64):=L.cap
  obtain ⟨select,tail⟩:=Notify.segments L
  obtain ⟨finishFill,call⟩:=Notify.segments tail
  have startOK:Small b (pc+9):=lim.down (by omega)
  have lo:10<index σ 8:=by omega
  obtain ⟨s,T,first,read,filtered,clean,cost⟩:=
    prepare (C:=C) (I:=I) select atPc startOK resident.page resident.regs axesDeck (fun _ h=>h) lo hi
  have prior:Done σ s (pc+9) (chosen x j).length name (chosen x j):=filtered
  obtain ⟨v,ys,_,ev,exactLen,sameSet,fin,price⟩:=
    promote (H:=T) (C:=C) (I:=I) finishFill (lim.down (show pc+13≤pc+64 by omega))
      prior (page_live pre child.key resident.page) low seed last size
  have shape':Shape σ cursor p q base g (grand u) d ys.length:=by rw [exactLen];exact shape
  obtain ⟨deck,ret⟩:=shape'.receive fin (lim.down (by omega))
  have after:=resident.survives clean
  have src:=Anchor.anchored orig bank pin pre sites valid child (0:ParityPrice.Lex P)
  obtain ⟨m,V,e⟩:=after.equipped
  have door:Notify.Wide sc u x k j v T name (bid z buf (grand u) x j) mapping
      c g top m r w (pc+13) cursor p q base d V ys:=
    ⟨fin.endPC,shape.directory.hi.down (by have:=shape.root;omega),ret.trans entry,deck,
      e,after.masks,after.panel⟩
  obtain ⟨τ,Y,t,run,hit,frame,pay⟩:=
    Notify.broadcast (C:=C) (I:=I) (pc:=pc+13) call finish absent pre axis sites child src sameSet (Nat.le_of_eq exactLen) door
  rw [exactLen] at frame pay
  refine ⟨τ,Y,_,(read.append ev).append run,hit,⟨?_,frame.data.trans fin.matrix,frame.out.trans fin.result⟩,
    Nat.add_le_add (Nat.add_le_add cost price) pay⟩
  intro i si scratch left right
  rw [frame.keep _ si scratch left right]
  have :=either d p q
  have :=shape.dest
  rw [exactLen] at fin
  exact fin.keep _ si (by omega) (by omega) (by omega) (by omega)


theorem padded_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (padded pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^depth (6*grand u))
    (shape:Shape σ cursor p q base g (grand u) (depth (6*grand u)) (2^depth (6*grand u))) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (2^depth (6*grand u)) ∧
        cost≤186*grand u+1+(4*(2^depth (6*grand u))+1)+Notify.price (grand u) r w (depth (6*grand u)) (2^depth (6*grand u))) := by
  obtain ⟨_,live⟩:=track
  have lim:(axes x).length≤6*grand u:=(a.state.bounded live).2
  have cols:(chosen x j).length≤6*grand u:=Nat.le_trans (List.length_filter_le _ _) lim
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    rename_i _ _ _ _ _ k _
    have valid:¬Sealed x.line x.book k:=by
      intro sealedOk
      have fresh:Sealed x.pre.line x.book k:=by
        unfold Sealed
        rw [trail.structural.1,trail.structural.2.1]
        exact sealedOk
      exact fresh.notFalling sites.pay
    refine ⟨k,δ,rfl,?_⟩
    intro resident entry
    obtain ⟨τ,Y,cost,run,hit,frame,pay⟩:=
      reusable (C:=C) (I:=I) L atPc finish absent resident shape low seed last entry axesDeck hi bank pin
        orig (a.before closed) trail.structural.2.2.2.1 sites valid child (Nat.le_trans cols room)
    exact ⟨τ,Y,cost,run,hit,frame,by omega⟩
  | _=>contradiction

/-- Any release preserves the complete shape-only tapes. Only the two
working cursors need to be reset by the caller. -/
theorem Shape.rearm (h:Shape σ cursor p q base g n d v)
    (run:Agenda.Frame σ τ p q v)
    (head:index τ 11=cursor) (seed:index τ 8=Agenda.seed d p q) :
    Shape τ cursor p q base g n d v := by
  have lo:=h.pStart
  have hi:=h.qStart
  have hold (i:Nat) (lt:i≤16) (ok:i<6 ∨ 11<i) : index τ i=index σ i :=
    run.keep i (h.directory.hi.down (by have:=h.root;omega)) ok
      (.inl (by omega)) (.inl (by omega))
  refine ⟨⟨h.prepare.lo,h.prepare.hi,head,?_⟩,
    (hold 12 (by decide) (.inr (by decide))).trans h.limit,h.region,
    ⟨h.directory.lo,h.directory.hi,?_⟩,h.root,h.disjoint,
    (hold 2 (by decide) (.inl (by decide))).trans h.empty,
    (hold 13 (by decide) (.inr (by decide))).trans h.row,
    (hold 14 (by decide) (.inr (by decide))).trans h.parent,
    (hold 15 (by decide) (.inr (by decide))).trans h.count,seed,lo,hi⟩
  · intro i j hit
    have bound:i<(Agenda.agenda d p q v).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have top:=h.prepare.lo
    have left:=h.region.left
    have right:=h.region.right
    exact (run.keep _ (h.prepare.hi.down (by omega)) (.inr (by omega))
      (.inl (by omega)) (.inl (by omega))).trans (h.prepare.cells _ _ hit)
  intro i j hit
  have bound:i<(Bisect.tree d q v base).length:=(List.getElem?_eq_some_iff.mp hit).choose
  have top:=h.root
  obtain ⟨left,right⟩:=h.disjoint
  exact (run.keep _ (h.directory.hi.down (by omega)) (.inr (by omega))
    (.inl (by omega)) (.inl (by omega))).trans (h.directory.cells _ _ hit)

#print axioms Shape.rearm
#print axioms padded_issue

#print axioms reusable


end Foreign.Exact.Select
end WordAudit
-- WordAuditBindChase.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Walk

open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}



structure Stay (σ τ:State b f) :Prop where
  keep:∀i,Small b i→i≠6→i≠10→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Stay.trans {υ:State b f} (a:Stay σ τ) (b₀:Stay τ υ):Stay σ υ:=
  ⟨fun i s x y=>(b₀.keep i s x y).trans (a.keep i s x y),b₀.data.trans a.data,b₀.out.trans a.out⟩
theorem Stay.move (σ:State b f) (n:Nat) (si:Small b i) (e:i=6 ∨ i=10):
    Stay σ (set σ i n):=⟨fun _ s x y=>Probe.set_index s si (by omega),rfl,rfl⟩
theorem Stay.jump (σ:State b f) (p:Nat) : Stay σ (go σ p):=⟨fun _ _ _ _=>rfl,rfl,rfl⟩
theorem Stay.step (σ:State b f) : Stay σ (next σ):=⟨fun _ _ _ _=>rfl,rfl,rfl⟩

def half (pc:Nat):List Code:=[
  .ordinary (.mov (.reg 6) (.reg 7)), .ordinary (.inc (.reg 10) (.reg 7)),
  .ordinary (.le (.reg 8) (.reg 10) (pc+14)),
  .ordinary (.inc (.reg 6) (.reg 6)), .ordinary (.inc (.reg 10) (.reg 10)),
  .ordinary (.le (.reg 8) (.reg 10) (pc+8)),
  .ordinary (.inc (.reg 10) (.reg 10)),.ordinary (.jump (pc+3))]

theorem chase (L:Lines b pc (half pc) prog) (start:σ.pc.val=pc+3) (n:Nat)
    (slow:index σ 6=left) (fast:index σ 10=q) (test:index σ 8=q+1+2*n)
    (ahead:left≤q) (lit:Small b 10) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (3+5*n) ∧
      τ.pc.val=pc+8 ∧ index τ 6=left+1+n ∧ Stay σ τ:=by
  induction n generalizing σ q left with
  | _ =>
    have cap:Small b (pc+8):=L.cap
    have bound:Small b (index σ 8):=(σ.ix _).isLt
    have s6:Small b 6:=lit.down (by decide)
    have s8:Small b 8:=lit.down (by decide)
    let v:=set σ 6 (index σ 6+1)
    let u:=set v 10 (index v 10+1)
    have v6:index v 6=left+1:=by unfold v;rw [set_ok (bound.down (by omega)),slow]
    have v10:index v 10=q:=(Probe.set_index lit s6 (by decide)).trans fast
    have u10:index u 10=q+1:=by unfold u;rw [set_ok (bound.down (by omega)),v10]
    have u6:index u 6=left+1:=(Probe.set_index s6 lit (by decide)).trans v6
    have fr:Stay σ u:=(Stay.move σ _ s6 (.inl rfl)).trans (Stay.move v _ lit (.inr rfl))
    have u8: index u 8=index σ 8:=fr.keep _ s8 (by decide) (by decide)
    have p4:v.pc.val=pc+4:=setpc start (cap.down (by omega))
    have p5:u.pc.val=pc+5:=setpc p4 (cap.down (by omega))
    have s:Run C I prog ⟨σ,H⟩ (.step ⟨u,H⟩) 2:=
      .more (L.issue (i:=3) (op:=.inc (.reg 6) (.reg 6)) (τ:=v) (show 3<8 by decide) start rfl rfl)
        (.one (L.issue (i:=4) (op:=.inc (.reg 10) (.reg 10)) (show 4<8 by decide) p4 rfl rfl))
    have e:=L.issue (C:=C) (I:=I) (H:=H) (i:=5) (op:=.le (.reg 8) (.reg 10) (pc+8))
      (τ:=if index u 8≤index u 10 then go u (pc+8) else next u) (show 5<8 by decide) p5 rfl rfl
    first
    | rw [ite_eq_left (by omega)] at e
      exact ⟨_,s.append (.one e),idx_eq cap,u6,fr.trans (Stay.jump _ _)⟩
    | rename_i n ih
      rw [ite_eq_right (by omega)] at e
      let w:=set (next u) 10 (index u 10+1)
      have p6:(next u).pc.val=pc+6:=nextpc p5 (cap.down (by omega))
      have p7:w.pc.val=pc+7:=setpc p6 (cap.down (by omega))
      have z:Run C I prog ⟨next u,H⟩ (.step ⟨go w (pc+3),H⟩) 2:=
        .more (L.issue (i:=6) (op:=.inc (.reg 10) (.reg 10)) (τ:=w) (show 6<8 by decide) p6 rfl rfl)
          (.one (L.issue (i:=7) (op:=.jump (pc+3)) (show 7<8 by decide) p7 rfl rfl))
      have fr':Stay u (go w (pc+3)):=(Stay.step u).trans ((Stay.move _ _ lit (.inr rfl)).trans (Stay.jump _ _))
      have w10:index (go w (pc+3)) 10=q+2:=by
        change index w 10=q+2
        unfold w
        rw [set_ok (bound.down (by omega)),u10]
      obtain ⟨τ,tail,pos,head,out⟩:=ih (σ:=go w (pc+3)) (left:=left+1)
        (idx_eq (cap.down (by omega))) ((Probe.set_index (σ:=next u) (k:=index u 10+1) s6 lit (by decide)).trans u6)
        w10 (by rw [fr'.keep _ s8 (by decide) (by decide),u8];omega) (by omega)
      refine ⟨τ,?_,pos,by omega,(fr.trans fr').trans out⟩
      rw [show 3+5*(n+1)=2+(1+(2+(3+5*n))) by omega]
      exact s.append (.more e (z.append tail))

theorem splitHalf (L:Lines b pc (half pc) prog) (start:σ.pc.val=pc) (d:Nat)
    (lo:index σ 7=q) (stop:index σ 8=q+2^d) (lit:Small b 10) (cap:Small b (pc+14)):
    ∃τ cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) cost ∧
      τ.pc.val=(if d=0 then pc+14 else pc+8) ∧ index τ 6=q+2^d/2 ∧ Stay σ τ ∧ cost≤3+5*(2^d/2):=by
  have bound:Small b (index σ 8):=(σ.ix _).isLt
  have s6:Small b 6:=lit.down (by decide)
  have s7:Small b 7:=lit.down (by decide)
  have s8:Small b 8:=lit.down (by decide)
  let v:=set σ 6 (index σ 7)
  let u:=set v 10 (index v 7+1)
  have pos:0<2^d:=Nat.two_pow_pos d
  have v6:index v 6=q:=by unfold v;rw [set_ok (bound.down (by omega)),lo]
  have v7:index v 7=q:=(Probe.set_index s7 s6 (by decide)).trans lo
  have u10:index u 10=q+1:=by unfold u;rw [set_ok (bound.down (by omega)),v7]
  have u6:index u 6=q:=(Probe.set_index s6 lit (by decide)).trans v6
  have fr:Stay σ u:=(Stay.move σ _ s6 (.inl rfl)).trans (Stay.move v _ lit (.inr rfl))
  have u8:index u 8=q+2^d:=(fr.keep _ s8 (by decide) (by decide)).trans stop
  have p1:v.pc.val=pc+1:=setpc start (cap.down (by omega))
  have p2:u.pc.val=pc+2:=setpc p1 (cap.down (by omega))
  have s:Run C I prog ⟨σ,H⟩ (.step ⟨u,H⟩) 2:=
    .more (L.issue (i:=0) (op:=.mov (.reg 6) (.reg 7)) (τ:=v) (show 0<8 by decide) start rfl rfl)
      (.one (L.issue (i:=1) (op:=.inc (.reg 10) (.reg 7)) (show 1<8 by decide) p1 rfl rfl))
  have e:=L.issue (C:=C) (I:=I) (H:=H) (i:=2) (op:=.le (.reg 8) (.reg 10) (pc+14))
    (τ:=if index u 8≤index u 10 then go u (pc+14) else next u) (show 2<8 by decide) p2 rfl rfl
  cases d with
  | zero =>
    rw [Nat.pow_zero] at u8
    rw [ite_eq_left (by omega)] at e
    exact ⟨_,_,s.append (.one e),idx_eq cap,u6,fr.trans (Stay.jump _ _),by decide⟩
  | succ d =>
    have pd:0<2^d:=Nat.two_pow_pos d
    rw [Nat.pow_succ] at u8 ⊢
    rw [ite_eq_right (by omega)] at e
    have t8:index (next u) 8=q+1+1+2*(2^d-1):=by
      change index u 8=_
      omega
    obtain ⟨τ,run,pc',head,kept⟩:=chase (C:=C) (I:=I) (H:=H) L (nextpc p2 (cap.down (by omega)))
      _ (left:=q) (σ:=next u) u6 u10 t8 (by omega) lit
    exact ⟨τ,_,s.append (.more e run),pc',by omega,fr.trans ((Stay.step _).trans kept),by omega⟩

#print axioms chase
#print axioms splitHalf
end Foreign.Exact.Walk
end WordAudit
