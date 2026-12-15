import WordAuditTree
import WordCPUFork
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

namespace Foreign.Bisect
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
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
end Foreign.Bisect
end WordAudit
