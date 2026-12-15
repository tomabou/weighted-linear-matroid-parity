import WordFieldRosterCPU
import WordGaugeStamp
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

def wipe : Cmd := .loop .outer (.reg .terms)
  (.store .gram (lit 14) (lit 3) (.reg .outer) .zero)

def paint : Cmd := .loop .outer (read0 9) (.store .gram (lit 14) (lit 3) (label 2 .outer) skip)

def cursor : Cmd := .both wipe paint

def Flags (h : Mem b) (N : Nat) (xs : List Nat) :=
  ∀i<N, get h .gram 14 3 i=if i∈xs then 1 else 0

theorem blank (a : Const ρ) (n : atReg ρ .terms N) (h : Mem b) :
    ∃g, Exec h ρ wipe g (1+(1+N*42)+2) ∧ Panel h g 3 ∧ Flags g N [] := by
  have walk (j : Nat) (lim : j≤N) :
      ∃g,Steps h ρ .outer (.store .gram (lit 14) (lit 3) (.reg .outer) .zero)
        j g (1+j*42) ∧ Panel h g 3 ∧ ∀i<j,get g .gram 14 3 i=0 := by
    induction j with
    | zero=>exact ⟨_,.start,.refl,fun _ p=>False.elim (Nat.not_lt_zero _ p)⟩
    | succ j ih=>
      obtain ⟨g,r,v,o⟩:=ih (by omega)
      have c : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
      have small:=n.small.down (show j≤N by omega)
      rw [Nat.succ_mul,←Nat.add_assoc,show 42=39+3 by decide,←Nat.add_assoc]
      refine ⟨_,.step r small (.store (c.literal _ (by decide)) (c.literal _ (by decide))
        (var_read (one_bound small)) zero_read),v.putAt _ _,?_⟩
      intro i m
      rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide))
        (n.small.down (by omega)) _ _ _ (nat_fits small_zero)]
      split
      · rfl
      next ne=>
        have n : i≠j:=fun h=>ne ⟨rfl,rfl,rfl,h⟩
        exact o i (by omega)
  obtain ⟨g,r,v,o⟩:=walk _ (Nat.le_refl N)
  exact ⟨_,.loop (var_read n) r,v,by simpa [Flags] using o⟩

theorem paintKey (a : Const ρ) (m : j<xs.length) (f : From h 2 xs)
    (del : atReg ρ .old (except loss)) (hi : Small b xs.length)
    (key : Small b (atAxis xs j+1)) :
    Eval h (bind ρ .outer j) (label 2 .outer) (atAxis xs j) 36 ∧
    Eval h (bind ρ .outer j) skip (retain loss (atAxis xs j)).toNat 42 := by
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have idx : atReg (bind ρ .outer j) .outer j:=one_bound (hi.down (Nat.le_of_lt m))
  have read:=lookup (d:=9) ok idx f (by decide) m .id
  refine ⟨read,?_⟩
  have oldreg : atReg (bind ρ .outer j) .old (except loss):=del
  have qfit:=del.fit
  have minus:=Eval.mul (h:=h) (var_read ok.neg) (var_read oldreg) (by
    unfold Fits at *;simp only [Int.neg_mul,Int.one_mul,Int.natAbs_neg];exact qfit)
  have delta:=Eval.add read minus (by
    simp only [Int.neg_mul,Int.one_mul]
    unfold Fits at *;unfold Small at key
    cases loss <;>simp only [except] at * <;>omega)
  simp only [Int.neg_mul,Int.one_mul] at delta
  by_cases eq : (atAxis xs j:Int)=except loss
  · have e : (atAxis xs j:Int) + -except loss=0:=by omega
    rw [e] at delta
    simp only [retain,eq,ne_eq,not_true_eq_false,decide_false,Bool.toNat_false]
    exact .yes delta zero_read
  have e : (atAxis xs j:Int) + -except loss≠0:=by omega
  rw [show retain loss (atAxis xs j)=true from decide_eq_true eq]
  exact .no delta e (var_read ok.one)


theorem stamp (a : Const ρ) (del : atReg ρ .old (except loss)) (n : atReg ρ .terms N)
    (src : State old B L xs) (cap : Small b xs.length) (nd : xs.Nodup) (dim : ∀i∈xs,i<N) :
    ∃g, Exec old ρ cursor g ((1+(1+N*42)+2)+(32+(1+xs.length*118)+2)) ∧
      Panel old g 3 ∧ Flags g N (Stamp.rest xs loss) := by
  obtain ⟨h,v,frame,init⟩:=blank a n old
  have walk (j : Nat) (lim : j≤xs.length) :
      ∃g,Steps h ρ .outer (.store .gram (lit 14) (lit 3) (label 2 .outer) skip)
        j g (1+j*118) ∧ Panel old g 3 ∧ Flags g N ((xs.take j).filter (retain loss)) := by
    induction j with
    | zero=>exact ⟨_,.start,frame,by simpa using init⟩
    | succ j ih=>
      obtain ⟨g,r,s,o⟩:=ih (by omega)
      have small : Small b (atAxis xs j+1):=n.small.down (dim _ (Flat.axis_mem lim))
      have f:=s.keep a (by decide) (by decide) src.keys
      obtain ⟨x,y⟩:=paintKey a lim f del cap small
      have c : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
      rw [Nat.succ_mul,←Nat.add_assoc,show 118=115+3 by decide,←Nat.add_assoc]
      refine ⟨_,.step r (cap.down (by omega)) (.store (c.literal _ (by decide))
        (c.literal _ (by decide)) x y),s.putAt _ _,?_⟩
      intro i mi
      have ft : Small b (retain loss (atAxis xs j)).toNat:=a.space.down (by
        cases retain loss (atAxis xs j)<;>decide)
      have move : xs.take (j+1)=xs.take j++[atAxis xs j]:=by
        rw [List.take_add_one,List.getElem?_eq_getElem (show j<xs.length from lim),Cash.axis_eq lim];rfl
      rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide))
        (n.small.down (Nat.le_of_lt mi)) _ _ _ (nat_fits ft),o i mi,move,List.filter_append]
      by_cases e : i=atAxis xs j
      · subst i
        cases h : retain loss (atAxis xs j)<;>simp [h]
      cases h : retain loss (atAxis xs j)<;>simp [h,e]
  obtain ⟨g,r,s,f⟩:=walk _ (Nat.le_refl xs.length)
  rw [List.take_length,filter nd] at f
  have rd : Eval h ρ (read0 9) xs.length 32:=by
    rw [←src.count,←frame.data _ (a.space.down (by decide)) _ small_zero (.inl (by decide)) 9]
    exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))
  exact ⟨_,.both v (.loop rd r),s,f⟩

#print axioms stamp
end Roster.Journal
end Salary
end WordRAM.Native.Low32
