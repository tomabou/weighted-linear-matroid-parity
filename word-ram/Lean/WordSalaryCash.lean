import WordSalaryCode
import WordSalaryBatch
import WordAuditRoots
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

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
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

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)

namespace Cash
open Codegen (Header Data Plan)
open Flat (Clean writing Kept At triple two base baseNext)
variable {A : Nat→Form} {c : Nat}

def Names (h : Mem b) (L : List Nat) :=
  ∀j<L.length,get h .gram 9 j 3=Flat.atAxis L j

def Dir (h : Mem b) (L : List Nat) (dir : Nat→Nat) :=
  ∀i∈L,get h .gram 10 i 0=dir i

def set : Cmd := .store .gram (lit 10) (Codegen.info 3) .zero (baseNext .old)
def sync : Cmd := .loop .old (.reg .tj) set

structure Held (old h : Mem b) : Prop where
  data : ∀p,Small b p → p≠10 → ∀i j,get h .gram p i j=get old .gram p i j
  other : h .digit=old .digit

theorem Held.refl : Held old old := ⟨fun _ _ _ _ _=>rfl,rfl⟩
theorem Held.putAt (q : Held old h) (i v : Nat) : Held old (put h .gram 10 i 0 v) := by
  constructor
  · intro p sp ne j l
    rw [←q.data _ sp ne]
    simp [get,put,idx_eq sp,ne]
  · rw [←q.other];funext i j k;simp [put]

theorem Held.keep (q : Held old h) (v : Has sc old n i X) : Has sc h n i X := by
  obtain ⟨α,z,e⟩ := v.present
  refine ⟨α,⟨z.addr,?_,z.bound⟩,e⟩
  intro j mj;rw [q.data 0 small_zero (by decide)];exact z.read _ mj

theorem axis_eq (lt : t<L.length) : Flat.atAxis L t=L[t] := by
  rw [Flat.atAxis,List.getElem?_eq_getElem lt];rfl

theorem sweep (p : Header ρ n r L.length o) (d : Names old L) (nd : L.Nodup)
    (t : Nat) (le : t≤L.length) :
    ∃ h fee, Steps old ρ .old set t h fee ∧ Held old h ∧ fee≤1+63*t ∧
      (∀j<t,get h .gram 10 (Flat.atAxis L j) 0=(r+2*j+1:Nat)) ∧
      (∀i,Small b i→i∉L→get h .gram 10 i 0=get old .gram 10 i 0) := by
  induction t with
  | zero => exact ⟨_,_,.start,.refl,by omega,by simp,fun _ _ _=>rfl⟩
  | succ t ih =>
    obtain ⟨g,q,prev,held,bnd,oldSlots,other⟩:=ih (by omega)
    have sm := p.len.small.down (show t≤L.length by omega)
    have atT : At (bind ρ .old t) r L.length t :=
      ⟨⟨one_saved p.one (by decide),one_saved p.neg (by decide),p.space⟩,
        one_saved p.start (by decide),one_saved p.len (by decide),one_bound sm⟩
    have a : Eval g (bind ρ .old t) (Codegen.info 3) (Flat.atAxis L t) 28 := by
      rw [←d t le,←held.data 9 (p.space.down (by decide)) (by decide)]
      exact .load (atT.literal 9 (by decide)) (var_read atT.idx) (atT.literal 3 (by decide))
    have lim : Small b (r+2*t+1) := p.room.down (by omega)
    have exec : Exec g (bind ρ .old t) set
        (put g .gram 10 (Flat.atAxis L t) 0 (r+2*t+1:Nat)) 60 :=
      .store (atT.literal 10 (by decide)) a zero_read (atT.next atT.idx lim)
    have s : Small b 10 := p.space.down (by decide)
    refine ⟨_,_,.step prev sm exec,held.putAt _ _,by omega,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · have jl : j<L.length := by omega
        have ne : Flat.atAxis L j≠Flat.atAxis L t := by
          rw [axis_eq jl,axis_eq le]
          intro e
          have := nd.getElem_inj.mp e
          omega
        rw [read_put _ _ _ s (Seed.fits_get (d _ jl)) small_zero _ _ _ (nat_fits lim),
          ite_eq_right (by simp [ne])]
        exact oldSlots _ lt
      exact written s (Seed.fits_get (d _ le)) small_zero (nat_fits lim)
    intro i si no
    have ne : i≠Flat.atAxis L t := fun e=>no (e.symm ▸ Flat.axis_mem le)
    rw [read_put _ _ _ s si small_zero _ _ _ (nat_fits lim),ite_eq_right (by simp [ne])]
    exact other i si no

theorem pin (p : Header ρ n r L.length o) (d : Names old L) (nd : L.Nodup) :
    ∃ h fee, Exec old ρ sync h fee ∧ Held old h ∧ fee≤4+63*L.length ∧
      Dir h L (pick L r) ∧
      (∀i,Small b i→i∉L→get h .gram 10 i 0=get old .gram 10 i 0) := by
  obtain ⟨h,q,prev,held,bnd,oldSlots,other⟩:=sweep p d nd _ (Nat.le_refl _)
  refine ⟨_,_,.loop (var_read p.len) prev,held,by omega,?_,other⟩
  intro i mi
  have lt:=List.idxOf_lt_length_iff.mpr mi
  have eq:=oldSlots _ lt
  rw [axis_eq lt,List.getElem_idxOf lt] at eq
  exact eq

def work : Cmd := .both Codegen.prep (.both batch sync)

def pay (n m : Nat) := 8+376*m+allowance n m

structure Shield (old h : Mem b) (n r : Nat) : Prop where
  data : ∀i<r,∀k<n+1,get h .gram 0 i k=get old .gram 0 i k
  grid : ∀p,Small b p → 2≤p → p≠10 → ∀ i j,get h .gram p i j=get old .gram p i j
  other : h .digit=old .digit

theorem Shield.keep (q : Shield old h n r) (lt : i<r) (v : Has sc old n i X) :
    Has sc h n i X := by
  obtain ⟨α,z,e⟩ := v.present
  refine ⟨α,⟨z.addr,?_,z.bound⟩,e⟩
  intro j mj;rw [q.data i lt j mj];exact z.read _ mj

structure Given (old : Mem b) (L : List Nat) (q : Nat→Plan) : Prop where
  names : Names old L
  data : Data old L q

variable {q : Nat→Plan}

theorem machine (p : Header ρ n r L.length o) (d : Given old L q) (nd : L.Nodup)
    (eq : ∀i,(q i).make o=A i)
    (post : Mem b→Prop)
    (next : ∀ g,Clean old g→Script g r L A→
      ∃ h fee,Exec g ρ batch h fee ∧ Frame g h n r ∧ post h ∧ fee≤allowance n L.length) :
    ∃ h fee,Exec old ρ work h fee ∧ Shield old h n r ∧
      Dir h L (pick L r) ∧ (∀i,Small b i→i∉L→get h .gram 10 i 0=get old .gram 10 i 0) ∧
      (∃h',Held h' h ∧ post h') ∧ fee≤pay n L.length := by
  obtain ⟨g,_,a,cl,scr,la⟩:=Codegen.prepare p d.data eq
  obtain ⟨h,_,e,f,val,le⟩:=next g cl scr
  have freeze : Flat.Freeze.Saved g h:=Flat.Freeze.save e (by simp [Flat.Freeze.onlyZero,batch,row,cycle])
  have gr (i : Nat) (sm : Small b i) (lo : 2≤i) (j k : Nat) :
      get h .gram i j k=get old .gram i j k := by
    rw [←freeze _ sm (by omega),←cl.grid _ sm (by omega)]
  have names : Names h L := by
    intro j mj; rw [gr 9 (p.space.down (by decide)) (by decide)]
    exact d.names j mj
  obtain ⟨out,_,syn,hd,ls,dirs,same⟩:=pin p names nd
  refine ⟨out,_,.both a (.both e syn),⟨?_,?_,hd.other.trans (f.other.trans cl.other.symm)⟩,dirs,?_,
    ⟨h,hd,val⟩,by unfold pay;omega⟩
  · intro i mi k mk
    rw [hd.data _ small_zero (by decide),f.data _ mi _ mk,←cl.grid 0 small_zero (by decide)]
  · intro i si lo ne j k
    rw [hd.data _ si ne,gr _ si lo]
  intro i sm no
  rw [same i sm no,gr 10 (p.space.down (by decide)) (by decide)]

#print axioms machine
end Cash
end Salary
end WordRAM.Native.Low32

