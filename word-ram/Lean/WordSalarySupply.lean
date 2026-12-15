import WordSalaryLoad
import WordThreadRoster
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

namespace Gather
open WordBootAuxCPU (atPC)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}

theorem rowMajor (R w n : Nat) :
    (WordRAM.order R w).filterMap (desc w n) =
      (List.range (R*w)).filterMap (fun j=>if j<n then some (n-1-j) else none) := by
  induction R with
  | zero=>simp [WordRAM.order]
  | succ r ih=>
    rw [WordRAM.order,List.range_succ,List.flatMap_append,List.filterMap_append,Nat.succ_mul,
      List.range_add,List.filterMap_append,←ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,cells,List.filterMap_map]
    rfl

theorem order (cap : n≤R*w) :
    (WordRAM.order R w).filterMap (desc w n)=(List.range n).reverse := by
  let f := fun j=>if j<n then some (n-1-j) else none
  have eq (L : List Nat) (lt : ∀i∈L,i<n) :
      L.filterMap f=L.map (fun j=>n-1-j) := by
    induction L with
    | nil=>rfl
    | cons i L ih=>
      rw [List.filterMap_cons,ih (fun _ m=>lt _ (List.mem_cons_of_mem _ m))]
      simp [f,lt i List.mem_cons_self]
  have tail : ((List.range (R*w-n)).map (fun x=>n+x)).filterMap f=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i mi
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp mi
    exact ite_eq_right (by omega)
  rw [rowMajor,show R*w=n+(R*w-n) by omega,List.range_add,List.filterMap_append,tail,
    List.append_nil,eq _ (fun _ m=>List.mem_range.mp m)]
  apply List.ext_getElem (by simp)
  intro i a b
  simp [List.getElem_reverse]

open Consult.Roster
open Mixed (digit)
open WordFredman (Cell)

variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat} {ot : Nat→Int}
theorem row (t : TripleTable file V M m R w K)
    (p : Slot sc M V (desc w n) m a X α) (cap : n≤R*w) (sz : Within n α 16) :
    Row file.aux a R w n α := by
  refine ⟨cap,sz,?_⟩
  intro i hi j hj hj'
  rw [t.aux.digits _ hi _ p.live _ hj,p.dig]
  simp [desc,hj']

theorem offset (en : Enabled T sc u x) (i : x.line.desk.s.Sender) :
    Tagged sc (List.range (grand u)) (Raw.offset x i.val) (Mixed.digit en .idle i) ∧
      Within (grand u) (Mixed.digit en .idle i) 16 := by
  have c:=en.catalogue
  have e:=c.tree.encode c.equation i
  have labels : x.line.desk.s.ls=List.range (grand u) :=
    en.reached.authorized.1.state.toRoundInvariant.folios.correspon.labels
  rw [←labels]
  constructor
  · exact joined e e
  intro l _
  have := c.tree.bounded i l
  change -16 ≤ c.tree.digit i l+c.tree.digit i l ∧ c.tree.digit i l+c.tree.digit i l ≤16
  omega

def Bound (en : Enabled T sc u x) (Q : Slots)
    (R w m : Nat) (M : Nat→Int) (V : Store) (ot : Nat→Int) (owner : Cell→Nat) :=
  Common en Q .idle (desc w (grand u)) R w m M V ot owner

theorem supply (s : Setup file.env a d R w)
    (layout : Placed prog pc) (room : Small b (pc+10))
    (size : Small b (grand u+1)) (width : 0<w) (cap : grand u≤R*w)
    (count : atReg file.env .terms (grand u))
    (table : TripleTable file V M m R w K)
    (p : Bound en Q R w m M V ot owner)
    (select : (a=Q.origin ∧ X=now x) ∨
      (∃i∈Raw.plus x, a=Q.sender i ∧ X=Raw.offset x i)) :
    ∃ out, Run C I prog (atPC σ file pc) (.step (atPC σ out (pc+10))) (14+48*grand u) ∧
      Frame file.main out.main (grand u) d ∧ Write.Stable file.main out.main ∧ out.aux=file.aux ∧
      TripleTable out V M m R w K ∧ Has sc out.main (grand u) d X := by
  have data : ∃α,Row file.aux a R w (grand u) α ∧ Tagged sc (List.range (grand u)) X α := by
    rcases select with ⟨rfl,rfl⟩|⟨i,mi,rfl,rfl⟩
    · refine ⟨ot,row table p.base cap ?_,p.origin⟩
      intro l _
      have := p.align l
      have := Signed.center x.line.desk.shelf.B l
      omega
    have role : x.line.desk.s.g.role i=.plus := _root_.of_decide_eq_true (List.mem_filter.mp mi).2
    obtain ⟨tag,bnd⟩:=offset en ⟨i,role⟩
    exact ⟨_,row table (p.send ⟨i,role⟩) cap bnd,tag⟩
  obtain ⟨α,tab,tag⟩:=data
  obtain ⟨out,run,f,h,aux,q,got⟩:=load (C:=C) (I:=I) (σ:=σ) layout room size width s count tab tag
  exact ⟨out,run,f,h,aux,
    ⟨q.br,q.bw,by rw [aux];exact table.aux,by
      intro i mi;unfold get;rw [f.other];exact table.main i mi,table.norm,table.size⟩,
    got⟩

#print axioms supply
#print axioms order
end Gather
end Salary
end WordRAM.Native.Low32

