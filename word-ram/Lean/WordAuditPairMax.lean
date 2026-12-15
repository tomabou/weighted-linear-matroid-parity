import WordAuditPairTraverse
import WordGaugeAwake
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}



open Chrono (tracks)
open Chrono.Tint (number)
variable {f₀:Nat→Nat} {m v₀:Nat}

def peak (f:Nat→Nat) :Nat→Nat
  | 0=>0
  | i+1=>max (f i) (peak f i)

theorem peakUpper (p:∀i<N,f₀ i≤m):peak f₀ N≤m:=by
  induction N with
  | zero=>simp [peak]
  | succ n ih=>exact Nat.max_le.mpr ⟨p n (by omega),ih (fun _ e=>p _ (by omega))⟩

theorem peakAbove (hi:i<N):f₀ i≤peak f₀ N:=by
  induction N with
  | zero=>omega
  | succ n ih=>
    by_cases e:i=n
    · subst i; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

theorem offset (l:BoardCalendar.Log F P) (hi:∀i∈l.desk.shelf.axes,i<N):
    peak (number l.desk) N=l.offset:=by
  apply Nat.le_antisymm
  · apply peakUpper
    intro i _
    unfold number
    split
    next m=>exact Desk.spareGt (List.mem_map_of_mem m)
    exact Nat.zero_le _
  have helper (xs:List Nat) (h:∀x∈xs,x<peak (number l.desk) N):
      Desk.spare xs≤peak (number l.desk) N:=by
    induction xs with
    | nil=>exact Nat.zero_le _
    | cons k ks ih=>exact Nat.max_le.mpr ⟨h _ List.mem_cons_self,
        ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))⟩
  apply helper
  intro x m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  have h:=peakAbove (f₀:=number l.desk) (hi _ mi)
  rw [number,ite_eq_left mi] at h
  exact h

def maxAt:=at8 0 (.reg .ti)
def gather (pc:Nat):List Code:=
  [.lit .ti 0,.lit .blocks 0,.branch (gap .width .ti) .zero (pc+8),
   .compute false .seen maxAt,.branch (gap .seen .blocks) .zero (pc+6),
   .compute false .blocks (.reg .seen),.compute false .ti (advance .ti),.branch .zero .zero (pc+2)]

theorem moveMax {off dst n:Nat} (X:Lines b pc (gather pc) prog)
    (layout:off<8 ∧ (gather pc).getD off (.ordinary .abort)=.branch e .zero (pc+dst))
    (read:Eval S.main S.env e v n) (le:v≤0):passage C I σ prog pc off dst S S (n+1+4):=by
  have s:Small b (pc+8):=X.cap
  have sm:Small b (pc+off):=s.down (by have:=layout.1;omega)
  have pos:(go σ (pc+off)).pc.val=pc+off:=idx_eq sm
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+off)) (H:=S) (target:=pc+dst) read Eval.zero
  unfold WordRAM.Native.chosen at ev
  rw [ite_eq_left (by omega)] at ev
  refine .one ?_
  unfold WordRAM.Native.Tick WordRAM.Native.fetch
  rw [pos,X.line off layout.1,layout.2]
  exact ev

structure Arms (ρ:Env b) (N k T:Nat):Prop extends Nest.State ρ N k where
  funds:atReg ρ .terms T
variable {T:Nat}
theorem oneMax (X:Lines b pc (gather pc) prog)
    (v:tracks S.main 0 N f₀) (c:Arms S.env N k T) (tr:atReg S.env .ti d)
    (old:atReg S.env .blocks (peak f₀ d)) (lo:d<N):
    ∃Y m,passage C I σ prog pc 2 2 S Y m ∧ m≤60 ∧ Y.main=S.main ∧ Y.aux=S.aux ∧
      Arms Y.env N k T ∧ atReg Y.env .ti (d+1:Nat) ∧ atReg Y.env .blocks (peak f₀ (d+1)):=by
  have go:passage C I σ prog pc 2 3 S S 10:=by
    have ev:=Do.branch (C:=C) (I:=I) (σ:=Ordinary.go σ (pc+2)) (H:=S) (target:=pc+8)
      (Freeze.test c.toConst c.width tr) Eval.zero
    unfold WordRAM.Native.chosen at ev
    rw [ite_eq_right (by omega)] at ev
    exact Shuttle.pass X ⟨by simp [gather],rfl⟩ ev
  let B:=setReg S .seen (f₀ d)
  have rd:Eval S.main S.env maxAt (f₀ d) 20:=by
    rw [←v d lo]
    exact .load (c.toConst.literal 8 (by decide)) zero_read (var_read tr)
  have read:passage C I σ prog pc 3 4 S B 22:=
    Shuttle.pass (op:=.compute false .seen maxAt) X ⟨by simp [gather],rfl⟩ (.compute rd rd.fits)
  have cs:Arms B.env N k T:=⟨⟨⟨c.one,c.neg,c.space⟩,c.width,c.parent⟩,c.funds⟩
  have seen:atReg B.env .seen (f₀ d):=one_bound (show Small b (f₀ d) from rd.fits)
  have gap₀:=Freeze.test (h:=B.main) cs.toConst seen (show atReg B.env .blocks (peak f₀ d) from old)
  have step:∃V n,passage C I σ prog pc 4 6 B V n ∧ n≤13 ∧ V.main=B.main ∧ V.aux=B.aux ∧
      Arms V.env N k T ∧ atReg V.env .ti d ∧ atReg V.env .blocks (peak f₀ (d+1)):=by
    by_cases h:f₀ d≤peak f₀ d
    · rw [peak,Nat.max_eq_right h]
      exact ⟨B,10,moveMax X ⟨by decide,rfl⟩ gap₀ (by omega),by decide,rfl,rfl,cs,tr,old⟩
    rw [peak,Nat.max_eq_left (by omega)]
    have skip:passage C I σ prog pc 4 5 B B 10:=by
      have ev:=Do.branch (C:=C) (I:=I) (σ:=Ordinary.go σ (pc+4)) (H:=B) (target:=pc+6)
        gap₀ Eval.zero
      unfold WordRAM.Native.chosen at ev
      rw [ite_eq_right (by omega)] at ev
      exact Shuttle.pass X ⟨by simp [gather],rfl⟩ ev
    let Y:=setReg B .blocks (f₀ d)
    have take:passage C I σ prog pc 5 6 B Y 3:=
      Shuttle.pass (op:=.compute false .blocks (.reg .seen)) X ⟨by simp [gather],rfl⟩ (.compute (var_read seen) seen.fit)
    exact ⟨Y,13,skip.andThen take,by decide,rfl,rfl,⟨⟨⟨c.one,c.neg,c.space⟩,c.width,c.parent⟩,c.funds⟩,
      tr,one_bound seen.small⟩
  obtain ⟨V,n,m,lim,v₁,v₂,c',tr',next⟩:=step
  have sm:=c.width.small.down (show d+1≤N from lo)
  have u:=Freeze.bump (h:=V.main) c'.toConst tr' sm
  let Y:=setReg V .ti (d+1:Nat)
  have up:passage C I σ prog pc 6 7 V Y 5:=
    Shuttle.pass (op:=.compute false .ti (advance .ti)) X ⟨by simp [gather],rfl⟩ (.compute u u.fits)
  have again:passage C I σ prog pc 7 2 Y Y 6:=moveMax (e:=.zero) X ⟨by decide,rfl⟩ Eval.zero (by decide)
  exact ⟨Y,_,((((go.andThen read).andThen m).andThen up).andThen again),by omega,v₁,v₂,
    ⟨⟨⟨c'.one,c'.neg,c'.space⟩,c'.width,c'.parent⟩,c'.funds⟩,one_bound sm,next⟩


theorem maxLoaded (X:Lines b pc (gather pc) prog)
    (v:tracks S.main 0 N f₀) (c:Arms S.env N k T):
    ∃Y m,passage C I σ prog pc 0 8 S Y m ∧ m≤12+60*N ∧ Y.main=S.main ∧ Y.aux=S.aux ∧
      Arms Y.env N k T ∧ atReg Y.env .blocks (peak f₀ N):=by
  have walk (d:Nat) (le:d≤N):
      ∃Y m,passage C I σ prog pc 0 2 S Y m ∧ m≤2+60*d ∧ Y.main=S.main ∧ Y.aux=S.aux ∧
        Arms Y.env N k T ∧ atReg Y.env .ti d ∧ atReg Y.env .blocks (peak f₀ d):=by
    induction d with
    | zero=>
      let A:=setReg S .ti 0
      let B:=setReg A .blocks 0
      have p:passage C I σ prog pc 0 1 S A 1:=
        Shuttle.pass (op:=.lit .ti 0) X ⟨by simp [gather],rfl⟩ (.lit _ fits_zero)
      have q:passage C I σ prog pc 1 2 A B 1:=
        Shuttle.pass (op:=.lit .blocks 0) X ⟨by simp [gather],rfl⟩ (.lit _ fits_zero)
      have init:atReg A.env .ti (0:Nat):=one_bound small_zero
      exact ⟨B,2,p.andThen q,by decide,rfl,rfl,⟨⟨⟨c.one,c.neg,c.space⟩,c.width,c.parent⟩,c.funds⟩,
        init,one_bound small_zero⟩
    | succ d ih=>
      obtain ⟨V,m,run,fee,f₁,f₂,a,t,h⟩:=ih (by omega)
      have z:tracks V.main 0 N f₀:=by rw [f₁];exact v
      obtain ⟨Y,n,q,cost,g₁,g₂,b,t',h'⟩:=oneMax (C:=C) (I:=I) (σ:=σ) X z a t h le
      exact ⟨Y,_,run.andThen q,by omega,g₁.trans f₁,g₂.trans f₂,b,t',h'⟩
  obtain ⟨Y,m,run,fee,p,q,s,t,h⟩:=walk N (Nat.le_refl _)
  have last:passage C I σ prog pc 2 8 Y Y 10:=
    moveMax (e:=gap .width .ti) X ⟨by decide,rfl⟩ (Freeze.test s.toConst s.width t) (by omega)
  exact ⟨Y,_,run.andThen last,by omega,p,q,s,h⟩

#print axioms maxLoaded
#print axioms offset
end WordAudit.Pairs.Build
