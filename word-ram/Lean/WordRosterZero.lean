import WordRosterLookup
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






namespace Roster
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



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

namespace Previous

open Gather (desc)
open Consult.Roster (Slot)
variable {m₀ : Nat}

def zeroes : Cmd := .loop .dig (.add (.reg .ti) (.reg .labels)) (.store .gram .zero .zero (.reg .dig) .zero)
def emitDir : Cmd:=.store .gram (lit 10) indexOf .zero target
def aliases : Cmd:=.loop .inner (.reg .tj) emitDir

structure Blank (old h : Mem b) (n j : Nat) : Prop extends Write.Stable old h where
  row : ∀l<j,get h .gram 0 0 l=0
  nonzero : ∀i,Small b i→0<i→∀k<n+1,get h .gram 0 i k=get old .gram 0 i k

theorem blank (a : Header ρ n l m R width j) (old : Mem b) :
    ∃h,Exec old ρ zeroes h (3+1+(5+3)*(n+1)+2) ∧ Blank old h n (n+1) := by
  have sz:=a.room.down (show n+1≤8*n+l+1 by omega)
  have go (t : Nat) (le : t≤n+1) :
      ∃h,Steps old ρ .dig (.store .gram .zero .zero (.reg .dig) .zero) t h (1+(5+3)*t) ∧
        Blank old h n t:=by
    induction t with
    | zero=>exact ⟨_,.start,.refl,fun _ l=>False.elim (by omega),fun _ _ _ _ _=>rfl⟩
    | succ t ih=>
      obtain ⟨g,q,p⟩:=ih (by omega)
      have st:=sz.down (show t≤n+1 by omega)
      have step : Exec g (bind ρ .dig t) (.store .gram .zero .zero (.reg .dig) .zero)
          (put g .gram 0 0 t 0) 5 :=
        .store zero_read zero_read (var_read (one_bound st)) zero_read
      rw [show 1+(5+3)*(t+1)=1+(5+3)*t+5+3 by omega]
      refine ⟨_,.step q st step,p.toStable.store _ _ _,?_,?_⟩
      · intro i mi
        rw [read_put _ _ _ small_zero small_zero (sz.down (by omega)) _ _ _ fits_zero]
        split
        · rfl
        rename_i ne; simp at ne; exact p.row i (by omega)
      intro i si pos k mk
      rw [read_put _ _ _ small_zero si (sz.down (by omega)) _ _ _ fits_zero,ite_eq_right (by omega)]
      exact p.nonzero _ si pos _ mk
  obtain ⟨h,p,q⟩:=go _ (Nat.le_refl _)
  have e : Eval old ρ (.add (.reg .ti) (.reg .labels)) (n+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read a.g) (var_read (show atReg _ .labels (1:Nat) from a.one))
      (by rw [←Int.natCast_add];exact nat_fits sz)
  rw [show 3+1+(5+3)*(n+1)+2=3+(1+(5+3)*(n+1))+2 by omega]
  exact ⟨_,.loop e p,q⟩

theorem Blank.has (q : Blank old h n (n+1)) (sc : Scalars P) :
    Has sc h n 0 0 :=
  ⟨fun _=>0,⟨small_zero,q.row,by intro i mi;simp⟩,Word.Shadow.zero _ _⟩

theorem Blank.keep (q : Blank old h n (n+1)) (pos : 0<i) {X : ParityPrice.Lex P}
    (v : Has sc old n i X) : Has sc h n i X := by
  obtain ⟨α,z,sh⟩:=v.present
  exact ⟨_,⟨z.addr,fun _ ml=>(q.nonzero _ z.addr pos _ ml).trans (z.read _ ml),z.bound⟩,sh⟩

def addr (u : Input F P) (x : Sheet F P) (i : Nat) := 8*grand u+(axes x).idxOf i

theorem publish (a : Header ρ (grand u) (axes x).length u.m R width j)
    (data : Tape old 8 (axes x)) (nd : (axes x).Nodup) :
    ∃g,Exec old ρ aliases g (1+(1+79*(axes x).length)+2) ∧ Cash.Held old g ∧
      Cash.Dir g (axes x) (addr u x) := by
  let L:=axes x
  have go (t : Nat) (le : t≤L.length) :
      ∃h, Steps old ρ .inner emitDir t h (1+79*t) ∧ Cash.Held old h ∧
        ∀i<t,get h .gram 10 (atAxis L i) 0=(8*grand u+i:Nat):=by
    induction t with
    | zero=> exact ⟨_,.start,.refl,fun _ l=>False.elim (by omega)⟩
    | succ t ih=>
      obtain ⟨g,r,p,done⟩:=ih (by omega)
      have lim : Small b t:=a.total.small.down (show t≤L.length by omega)
      have pos : Header (bind ρ .inner t) (grand u) L.length u.m R width t:=
        ⟨⟨a.one,a.neg,a.space⟩,a.g,a.total,a.rank,a.br,a.bw,one_bound lim,a.room,a.active⟩
      have src : Tape g 8 L:=
        ⟨(p.data 5 (a.space.down (by decide)) (by decide) _ _).trans data.count,
          fun _ mi=>(p.data 5 (a.space.down (by decide)) (by decide) _ _).trans (data.data _ mi)⟩
      have step : Exec g (bind ρ .inner t) emitDir
          (put g .gram 10 (atAxis L t) 0 (8*grand u+t:Nat)) 76:=
        .store (pos.literal 10 (by decide)) (position pos.toConst pos.pos src pos.total.small le)
          zero_read (targetAt pos le)
      have sz:=a.space.down (show 10≤66 by decide)
      have fit:=pos.room.down (show 8*grand u+t≤8*grand u+L.length+1 by omega)
      rw [show 1+79*(t+1)=1+79*t+76+3 by omega]
      refine ⟨_,.step r lim step,p.putAt _ _,?_⟩
      intro i mi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with lt|rfl
      · have il : i<L.length:=by omega
        have ne : atAxis L i≠atAxis L t:=by
          rw [Cash.axis_eq il,Cash.axis_eq le]
          intro e;have :=nd.getElem_inj.mp e;omega
        rw [read_put _ _ _ sz (Seed.fits_get (src.data _ il)) small_zero _ _ _ (nat_fits fit),
          ite_eq_right (by simp [ne])]
        exact done _ lt
      exact written sz (Seed.fits_get (src.data _ le)) small_zero (nat_fits fit)
  obtain ⟨g,r,p,v⟩:=go _ (Nat.le_refl _)
  refine ⟨_,.loop (var_read a.total) r,p,?_⟩
  intro i mi
  have lt:=List.idxOf_lt_length_iff.mpr mi
  have t:=v _ lt
  rw [Cash.axis_eq lt,List.getElem_idxOf] at t
  exact t

#print axioms publish
#print axioms blank

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

