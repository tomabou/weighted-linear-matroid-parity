import WordAuditPacking
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Foreign
open PortEpoch.Physical.Sparse (bitReal)

def primary : Expr := .load .digit (.reg .outer) (.reg .ti) .zero

def tipHandle : Expr := .load .label (.reg .dig) (.reg .terms) (.reg .scale)

def anchorCell : Expr := .load .digit tipHandle (.reg .ti) .zero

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
  orientation:∀d<grand u,WordRAM.get h .coeff d 1 0=ForestLine.coeff x.pre.line.desk.shelf.B d
  owner:∀d<grand u,WordRAM.get h .coeff d 2 c=bit (x.book.sets j (2*d))
  active:∀d<grand u,WordRAM.get h .coeff d 3 g=
    bit (decide (2*d∈bitReal sc u x.pre.line x.book k))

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
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P} {h:Mem b}

theorem bound_cell (B L:List Nat) (d:Nat) :
    -2≤Slice.digits B L d ∧ Slice.digits B L d≤2 := by
  have e:=Reopen.Gauge.smallCoeff B d
  unfold Slice.digits;split <;> omega

theorem getTag (dir:Directory h x j name tag mapping c top m r w (grand u) V)
    (_lay:Layout sc u x k j h mapping r w c g)
    (reg:Registers ρ (name i) c g) (mi:i∈chosen x j)
    (hd:d<grand u) (ix:atReg ρ .ti d) :
    Eval h ρ readTag (tag i d) 14 := by
  obtain ⟨sm,v⟩:=dir.find i mi
  obtain ⟨t,tm,ref⟩:=dir.anchor
  have ft:Eval h ρ tipHandle t 4:=by
    rw [←ref];exact .load (var_read reg.child) (var_read reg.two) (var_read reg.one)
  have lval:Eval h ρ primary (flat V (name i) d) 4:=by
    rw [←dir.matrix.cell _ sm _ hd]
    exact .load (var_read reg.atAxis) (var_read ix) zero_read
  have rval:Eval h ρ anchorCell (flat V t d) 7:=by
    rw [←dir.matrix.cell _ tm _ hd]
    exact .load ft (var_read ix) zero_read
  have sub:tag i d=flat V (name i) d+ -1*flat V t d:=by
    have hit:=v _ ref d hd
    omega
  have a1:=dir.matrix.bound _ sm d
  have a2:=dir.matrix.bound _ tm d
  have fit:=reg.four
  unfold Small at fit
  rw [sub]
  exact .add lval (.mul (var_read reg.minus) rval (by unfold Fits;omega)) (by unfold Fits;omega)

theorem getMask (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (lay:Layout sc u x k j h mapping r w c g)
    (reg:Registers ρ i c g) (hd:d<grand u) (ix:atReg ρ .ti d) :
    Eval h ρ mask (destination sc u x k j d) 14 := by
  let a:=bit (x.book.sets j (2*d))
  let b₀:=bit (decide (2*d∈bitReal sc u x.pre.line x.book k))
  let z:=ForestLine.coeff x.pre.line.desk.shelf.B d
  have fits:=reg.four
  have az:Fits b (a*b₀):=by
    have ea:a=1 ∨ a=0:=by unfold a bit;split <;> simp
    have eb:b₀=1 ∨ b₀=0:=by unfold b₀ bit;split <;> simp
    rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f]
    all_goals exact fits.down (by decide)
  have eq:destination sc u x k j d=z*(a*b₀):=by
    rw [target_cell pre mj k hd]
    by_cases own:x.book.sets j (2*d)=true <;>
      by_cases act:2*d∈bitReal sc u x.pre.line x.book k <;> simp [a,b₀,z,bit,own,act]
  have dz:=bound_cell x.pre.line.desk.shelf.B
    (Slice.reals u x.book j ((bitReal sc u x.pre.line x.book k).filter (x.book.sets j))) d
  have fit:Fits b (destination sc u x k j d):=by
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
  let target:=destination sc u x k j
  let f:=fun d=>tag i d + -target d
  have low (d:Nat) : -2≤target d ∧ target d≤2:=bound_cell _ _ _
  have cap (d:Nat) : -4≤f d ∧ f d≤4:=by
    have :=(src i mi).1 d
    have :=low d
    unfold f;omega
  have unit (d:Nat) (hd:d<grand u) (z:Int) :
      Eval h (bind2 ρ .ti .hit d z) diff (f d) 31:=by
    have r':=reg.iter d z
    have ix:atReg (bind2 ρ .ti .hit d z) .ti d:=
      counter (count.small.down (Nat.le_of_lt hd)) (by decide)
    have tagEv:=getTag dir lay r' mi hd ix
    have maskEv:Eval h (bind2 ρ .ti .hit d z) mask (target d) 14:=getMask pre mj lay r' hd ix
    have fits:=r'.four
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
        have keep:Eval h (bind2 ρ .ti .hit n z) replace z 33:=
          .yes e (var_read (accumulator fit))
        exact ⟨z,_,.step run ix fit keep,fit,by omega,
          by simp [WordGram.lexSign,zero,sgn]⟩
      have take:Eval h (bind2 ρ .ti .hit n z) replace (f n) 63:=.no e zero e
      have fresh:Fits b (f n):=reg.four.down (by have:=cap n;omega)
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
  have ef:f=(fun d=>tag i d-target d):=funext fun d=>by unfold f;omega
  rw [ef,subcode]
  unfold target grade
  omega
#print axioms scan_exact
#print axioms getMask
end Foreign
end WordAudit
