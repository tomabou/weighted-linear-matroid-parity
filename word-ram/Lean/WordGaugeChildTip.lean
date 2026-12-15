import WordGaugeDecoder
import WordGaugeClassArmed
import WordBasisLaunch
import WordAllocator

/-! Obtain the physical name and price label of the tip from current cut incidence. -/
namespace WordRAM.Native.Low32.Chrono.Spray.Tip
open ForestLine.Executable PortChart.Exit
open Ingest (dir bit)
open Lean.Grind Ordinary Probe ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordWide (lit)
open WordRAM.GaugeRelocated (computeAt)
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f i j N pc n l a q : Nat} {C:Codec F f} {I:InputROM b f}
  {σ:State b f} {H Y Z:File b} {h m t:Mem b} {prog:List Code} {ρ:Env b}
  {xs:List Nat} {name:Nat→Nat}


def pair (d:Nat):Expr:=.load .gram (lit 2) (.reg .dig) (lit d)
def actual:Expr:=.add (.test (.load .gram (lit 7) (.reg .dig) (pair 0)) (pair 1) (pair 0)) (.reg .scale)
def named:Expr:=.load .gram (lit 8) (lit 13) (.reg .outer)
def priced:Expr:=.add (.load .gram (lit 13) .zero (lit 3)) (.reg .outer)
def deposit:Cmd:=.both (.store .label (.reg .dig) (lit 2) (lit 1) (.reg .ti))
  (.store .label (.reg .dig) (lit 2) (lit 2) (.reg .tj))
def code:List Code:=[.compute false .outer actual,.compute false .ti named,
  .compute false .tj priced,.execute true deposit]

variable {P:Type} {w:Books P}

theorem locate (r:Const ρ) (child:atReg ρ .dig j)
    (first:get h .gram 2 j 0=dir (w.link j).1)
    (last:get h .gram 2 j 1=dir (w.link j).2)
    (member:get h .gram 7 j (dir (w.link j).1)=bit (w.sets j (w.link j).1))
    (room:Small b (a+w.tip j)):
    ∃q, Eval h ρ actual (w.tip j) q ∧ q≤40:=by
  have f:Eval h ρ (pair 0) (dir (w.link j).1) 8:=by
    rw [←first]
    exact .load (r.literal _ (by decide)) (var_read child) zero_read
  have l:Eval h ρ (pair 1) (dir (w.link j).2) 10:=by
    rw [←last]
    exact .load (r.literal _ (by decide)) (var_read child) (r.literal _ (by decide))
  have e:=Eval.load (a:=.gram) (r.literal (7:Nat) (by decide)) (var_read child) f
  rw [member] at e
  have out:∃n,Eval h ρ (.test (.load .gram (lit 7) (.reg .dig) (pair 0)) (pair 1) (pair 0)) (dir (w.tip j)) n ∧ n≤38:=by
    cases d:w.sets j (w.link j).1
    · rw [d] at e
      rw [Books.tip,ite_eq_right (by simp [d])]
      exact ⟨_,.yes e l,by decide⟩
    rw [d] at e
    rw [Books.tip,ite_eq_left d]
    exact ⟨_,.no e (by decide) f,by decide⟩
  obtain ⟨n,s,fee⟩:=out
  have eq:(dir (w.tip j):Int)+ -1=w.tip j:=by unfold dir;omega
  have go:=Eval.add s (var_read r.neg) (by rw [eq];exact nat_fits (room.down (by omega)))
  rw [eq] at go
  exact ⟨_,go,by omega⟩

structure Frame (H Y:File b) : Prop where
  main:Y.main=H.main
  regs:∀z,z≠.outer→z≠.ti→z≠.tj→Y.env z=H.env z
  other:∀v,v≠.label→Y.aux v=H.aux v
  read:∀x y z,Small b y→Small b z→y≠2∨(z≠1∧z≠2)→
    get Y.aux .label x y z=get H.aux .label x y z

theorem native (loc:Lines b pc code prog) (r:Const H.env) (child:atReg H.env .dig j)
    (first:get H.main .gram 2 j 0=dir (w.link j).1)
    (last:get H.main .gram 2 j 1=dir (w.link j).2)
    (member:get H.main .gram 7 j (dir (w.link j).1)=bit (w.sets j (w.link j).1))
    (lookup:get H.main .gram 8 13 (w.tip j)=i)
    (start:get H.main .gram 13 0 3=a)
    (room:Small b (a+w.tip j)):
    ∃Z q,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+4))) q ∧ q≤160 ∧
      Frame H Z ∧ get Z.aux .label j 2 1=i ∧ get Z.aux .label j 2 2=(a+w.tip j:Nat):=by
  have cap (x:Nat) (h:x≤4):Small b (pc+x):=loc.cap.down (by change pc+x≤pc+4;omega)
  obtain ⟨n,e,fee⟩:=locate r child first last member room
  let U:=save H .outer (w.tip j)
  have s₀:=computeAt (J:=H) (C:=C) (I:=I) (σ:=σ) (cap 0 (by decide)) (loc.line 0 (by decide)) e e.fits
  have p:atReg U.env .outer (w.tip j):=ownEnv _ _ e.fits
  have u:Const U.env:=⟨r.one,r.neg,r.space⟩
  have t:Eval H.main U.env named i 46:=by
    rw [←lookup]
    exact .load (u.literal _ (by decide)) (u.literal _ (by decide)) (var_read p)
  let V:=save U .ti i
  have s₁:=computeAt (J:=U) (C:=C) (I:=I) (σ:=σ) (cap 1 (by decide)) (loc.line 1 (by decide)) t t.fits
  have v:Const V.env:=⟨r.one,r.neg,r.space⟩
  have g:Eval H.main V.env priced (a+w.tip j:Nat) 38:=by
    have h:=Eval.load (a:=.gram) (h:=H.main) (v.literal (13:Nat) (by decide)) zero_read (v.literal (3:Nat) (by decide))
    rw [start] at h
    rw [Int.natCast_add]
    exact .add h (var_read (show atReg V.env .outer (w.tip j) from p)) (by rw [←Int.natCast_add];exact nat_fits room)
  let W:=save V .tj (a+w.tip j:Nat)
  have s₂:=computeAt (J:=V) (C:=C) (I:=I) (σ:=σ) (cap 2 (by decide)) (loc.line 2 (by decide)) g g.fits
  have l:Const W.env:=⟨r.one,r.neg,r.space⟩
  have hit:atReg W.env .dig j:=child
  let out:=put (put H.aux .label j 2 1 i) .label j 2 2 (a+w.tip j:Nat)
  have z:Exec H.aux W.env deposit out 24:=by
    have ti:atReg W.env .ti i:=ownEnv U .ti t.fits
    have tj:atReg W.env .tj (a+w.tip j:Nat):=ownEnv V .tj g.fits
    exact .both (.store (var_read hit) (l.literal _ (by decide)) (l.literal _ (by decide)) (var_read ti))
      (.store (var_read hit) (l.literal _ (by decide)) (l.literal _ (by decide)) (var_read tj))
  let Z:={W with aux:=out}
  have s₃:=Launch.executeAt (H:=W) (l:=true) (C:=C) (I:=I) (σ:=σ)
      (cap 3 (by decide)) (loc.line 3 (by decide)) z
  refine ⟨Z,_,.more s₀ (.more s₁ (.more s₂ (.one s₃))),by omega,⟨rfl,?_,?_,?_⟩,?_,?_⟩
  · intro z o t q;simp [Z,W,V,U,save,bind,o,t,q]
  · intro v l;rw [show Z.aux=out from rfl];funext x y z;simp [out,put,l]
  · intro x y z sy sz avoid
    simp only [Z,out,get,put,idx_eq sy,idx_eq sz];split_ifs <;> grind
  · change get out .label j 2 1=i
    unfold out
    rw [read_put _ _ _ child.small (r.space.down (by decide)) (r.space.down (by decide)) _ _ _ g.fits,
        read_put _ _ _ child.small (r.space.down (by decide)) (r.space.down (by decide)) _ _ _ t.fits]
    simp
  · change get out .label j 2 2=_
    unfold out
    rw [read_put _ _ _ child.small (r.space.down (by decide)) (r.space.down (by decide)) _ _ _ g.fits]
    simp

#print axioms native
end WordRAM.Native.Low32.Chrono.Spray.Tip

