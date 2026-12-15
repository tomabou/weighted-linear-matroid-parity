import WordGaugeScalar
import WordGaugeExtend
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open Balanced (Extend goal)
structure Inputs (sc : Scalars P) (x : Sheet F P) (h : Mem b) (B r : Nat) : Prop where
  zero : 0<r ∧ Val sc h 0 B 0 0
  base : ∀i∈axes x,dir i<r ∧ Val sc h (dir i) B 1 (x.book.p i)

def AllDepth (sc : Scalars P) (w : Books P) (h : Mem b) (B r t : Nat) :=
  ∀i,top r w i t<r+2*t ∧ Val sc h (top r w i t) B (2*t) (paid w t i)

def slots (x : Sheet F P) := 2*x.book.cs.length+3

theorem cutScan (ok : Ready sc u x) (tape : Extend old x.book (axes x) r)
    (cfg : Safe ρ r (slots x) B) (pre : Inputs sc x old B r)
    (t : Nat) (lt : t≤x.book.cs.length) :
    ∃h,Fast old h ρ r (2*t) ∧ AllDepth sc x.book h B r t := by
  induction t with
  | zero => exact ⟨_,.zero,fun _=>pre.zero⟩
  | succ t ih =>
    obtain ⟨h,fast,val⟩:=ih (by omega)
    have st:=ok.state.mounted.st
    have mk:=key_mem lt
    obtain ⟨mi,mj⟩:=st.escrow.axes mk
    obtain ⟨hi,ai⟩:=pre.base _ mi
    obtain ⟨hj,aj⟩:=pre.base _ mj
    obtain ⟨h₁,s₁,f₁,q⟩:=advance cfg fast (tape.links _ lt)
      (ai.keep fast.kept hi cfg.space) (aj.keep fast.kept hj cfg.space) (by unfold slots;omega)
    change Val sc h₁ (r+2*t) B 2 (x.book.p _+x.book.p _) at q
    rw [st.escrow.due _ mk] at q
    obtain ⟨low,up⟩:=val (tip x.book (key x.book t))
    have op:=tape.roll _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨h₂,s₂,f₂,c⟩:=advance cfg s₁ op (up.keep f₁ low cfg.space) q (by unfold slots;omega)
    rw [show 2*(t+1)=2*t+1+1 by omega]
    refine ⟨h₂,s₂,fun i=>?_⟩
    rw [pay lt,top]
    split
    next on =>
      rw [prior (Slice.docket st ok.state.mounted.stock.cab) lt on]
      exact ⟨by omega,c⟩
    obtain ⟨a,z⟩:=val i
    exact ⟨by omega,((z.keep f₁ a cfg.space).keep f₂ (by omega) cfg.space).mono (by omega)⟩

def heights (sc:Scalars P) (x:Sheet F P) (h:Mem b) (B r t:Nat) :=
  ∀j<t, Val sc h (addr x.book r j) B (2*x.book.cs.length+1) (H x.book (atAxis (axes x) j))

theorem leafScan (tape : Extend old x.book (axes x) r) (cfg : Safe ρ r (slots x) B)
    (pre : Inputs sc x old B r)
    (fast : Fast old h ρ r (2*x.book.cs.length))
    (val : AllDepth sc x.book h B r x.book.cs.length)
    (t : Nat) (lt : t≤(axes x).length) :
    ∃y,Fast old y ρ r (2*x.book.cs.length+t) ∧ Keep h y (r+2*x.book.cs.length) ∧
      heights sc x y B r t := by
  induction t with
  | zero => exact ⟨h,fast,.id,fun _ l=>False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    obtain ⟨y,step,frame,all⟩:=ih (by omega)
    obtain ⟨hi,pi⟩:=pre.base _ (axis_mem lt)
    obtain ⟨hj,q⟩:=val (atAxis (axes x) t)
    have op:=tape.leaf _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨z,next,fr,c⟩:=advance cfg step op (pi.keep step.kept hi cfg.space)
      (q.keep frame hj cfg.space) (by unfold slots;omega)
    refine ⟨z,next,frame.trans (fr.lower (by omega)),?_⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with earlier|rfl
    · exact (all j earlier).keep fr (by unfold addr;omega) cfg.space
    unfold paid at c
    rw [List.take_length] at c
    rw [addr,Nat.add_assoc]
    exact c.mono (by omega)

theorem leaf (tape : Extend old x.book (axes x) r)
    (val : heights sc x h B r (axes x).length)
    (mi : i∈axes x) :
    let d:=(get old .gram 1 (dir i) 0).toNat
    d<r+steps x.book (axes x) ∧ Val sc h d B (2*x.book.cs.length+1) (H x.book i) := by
  obtain ⟨j,mj,e⟩:=List.mem_iff_getElem.mp mi
  have e' : atAxis (axes x) j=i:=by simp [atAxis,List.getElem?_eq_getElem mj,e]
  rw [←e',tape.rev j mj,Int.toNat_natCast]
  exact ⟨by unfold addr steps;omega,val _ mj⟩

def aimSlot (x : Sheet F P) (r j : Nat) := r+steps x.book (axes x)+2*j+1
def goals (sc:Scalars P) (x:Sheet F P) (h:Mem b) (B r t:Nat) :=
  ∀j<t,Val sc h (aimSlot x r j) B (slots x) (goal x.book (key x.book j))

theorem tipIn (ok : Ready sc u x) (mj : j<x.book.cs.length) :
    tip x.book (key x.book j)∈axes x := by
  obtain ⟨a,b⟩:=ok.state.mounted.st.escrow.axes (key_mem mj)
  unfold tip;split <;> assumption

theorem aims (ok : Ready sc u x) (tape : Extend old x.book (axes x) r)
    (cfg : Safe ρ r (slots x) B) (pre : Inputs sc x old B r)
    (fast : Fast old h ρ r (steps x.book (axes x)))
    (val : heights sc x h B r (axes x).length)
    (t : Nat) (lt : t≤x.book.cs.length) :
    ∃y,Fast old y ρ r (steps x.book (axes x)+2*t) ∧ Keep h y (r+steps x.book (axes x)) ∧
      goals sc x y B r t := by
  induction t with
  | zero => exact ⟨h,fast,.id,fun _ l=>False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    obtain ⟨y,step,frame,all⟩:=ih (by omega)
    have mi:=tipIn ok lt
    obtain ⟨hi,p⟩:=pre.base _ mi
    obtain ⟨hj,q⟩:=leaf tape val mi
    have op:=tape.dbl _ lt
    rw [Nat.add_assoc] at op
    have h' := p.keep step.kept hi cfg.space
    obtain ⟨y₁,s₁,f₁,d⟩:=advance cfg step op h' h' (by unfold slots;omega)
    have op':=tape.aim _ lt
    rw [Nat.add_assoc,Nat.add_assoc r] at op'
    rw [←Nat.add_assoc] at d
    obtain ⟨z,next,fr,c⟩:=advance cfg s₁ op'
      ((q.keep frame hj cfg.space).keep f₁ (by omega) cfg.space) d (by unfold slots;omega)
    have eq : steps x.book (axes x)+2*(t+1)=steps x.book (axes x)+2*t+1+1:=by omega
    rw [eq]
    refine ⟨z,next,(frame.trans (f₁.lower (by omega))).trans (fr.lower (by omega)),?_⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with earlier|rfl
    · exact ((all j earlier).keep f₁ (by unfold aimSlot;omega) cfg.space).keep fr
        (by unfold aimSlot;omega) cfg.space
    unfold aimSlot
    rw [show r+steps x.book (axes x)+2*j+1=r+(steps x.book (axes x)+2*j+1) by omega]
    exact c

def count (x:Sheet F P) := steps x.book (axes x)+2*x.book.cs.length

theorem batchRun (ok : Ready sc u x) (tape : Extend old x.book (axes x) r)
    (cfg : Safe ρ r (slots x) B) (pre : Inputs sc x old B r)
    (cnt : atReg ρ .ti (count x)) :
    ∃y,Exec old ρ batch y (4+count x*181) ∧ Keep old y r ∧
      heights sc x y B r (axes x).length ∧ goals sc x y B r x.book.cs.length := by
  obtain ⟨h₁,s₁,v₁⟩:=cutScan ok tape cfg pre _ (Nat.le_refl _)
  obtain ⟨h₂,s₂,_,v₂⟩:=leafScan tape cfg pre s₁ v₁ _ (Nat.le_refl _)
  obtain ⟨h₃,s₃,fr,v₃⟩:=aims ok tape cfg pre s₂ v₂ _ (Nat.le_refl _)
  refine ⟨h₃,?_,s₃.kept,fun j hj=>(v₂ _ hj).keep fr (by unfold addr steps;omega) cfg.space,v₃⟩
  rw [show 4+count x*181=1+(1+count x*181)+2 by omega]
  exact .loop (var_read cnt) s₃.run

#print axioms batchRun
end WordRAM.Native.Low32.Flat.Main
