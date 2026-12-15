import WordClockTree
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

namespace Clock.Cuts
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

def dir (up:Bool) (test:Nat→Bool) (i:Nat) := test i != up

theorem locate (a:Nat) (hit:xs[a]?=some i) (f:Nat→Bool)
    (ord:xs.Pairwise (fun i j=>f j=true → f i=true)) :
    (xs.filter f).length=if f i then a+1+((xs.drop (a+1)).filter f).length
      else ((xs.take a).filter f).length := by
  have lo:a<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  have dec:xs=xs.take a ++ i::xs.drop (a+1):=by
    have z:=List.drop_eq_getElem_cons lo
    rw [List.getElem?_eq_getElem lo,Option.some.injEq] at hit
    rw [←hit,←z,List.take_append_drop]
  have info:=(List.pairwise_append.mp (show (xs.take a++ i::xs.drop (a+1)).Pairwise
    (fun i j=>f j=true → f i=true) from dec ▸ ord))
  have size:(xs.take a).length=a:=by rw [List.length_take,Nat.min_eq_left (by omega)]
  conv => lhs;rw [dec,List.filter_append,List.filter_cons,List.length_append]
  split
  next yes =>
    have all:(xs.take a).filter f=xs.take a:=
      List.filter_eq_self.mpr (fun _ h=>info.2.2 _ h i List.mem_cons_self yes)
    rw [all,List.length_cons,size];omega
  next no =>
    have empty:(xs.drop (a+1)).filter f=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro j h
      have := (List.pairwise_cons.mp info.2.1).1 j h
      exact fun p=>no (this p)
    simp [empty]

theorem boundary (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (eq:Desk sc u x lane sideBit up test H name mapping K m r w r₁ r₂ r₃ V M)
    (aa:index σ 3=r₁) (bb:index σ 4=r₂) (cc:index σ 5=r₃)
    (d:Nat) (tape:Data σ base (tree up d q xs.length base))
    (ptr:index σ 7=base) (zero:index σ 2=0)
    (lo:7<q) (hi:Small b (q+1+xs.length)) (cells:Loaded σ (q+1) name xs)
    (size:xs.length<2^d) (subset:xs⊆raw x lane sideBit)
    (ord:xs.Pairwise (fun i j=>dir up test j=true → dir up test i=true)) :
    ∃τ Y t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) t ∧ τ.pc.val=stop ∧
      index τ 6=q+(xs.filter (dir up test)).length ∧
      Desk sc u x lane sideBit up test Y name mapping K m r w r₁ r₂ r₃ V M ∧
      Frame σ τ ∧ t≤5+d*(274+2427*r+209*w) := by
  induction d generalizing σ H q base xs with
  | zero =>
    have h:xs=[]:=List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at size;omega)
    subst xs
    obtain ⟨s,start,at8,h6,_,e⟩:=fetchRow (C:=C) (I:=I) (H:=H) L atPc
      (Data.row (q:=q) (right:=0) (left:=0) tape) ptr zero
    rw [ite_eq_left rfl] at at8
    obtain ⟨τ,last,p,h6',clean⟩:=leaf (C:=C) (I:=I) (H:=H) L at8 fin (hi.down (by omega)) h6
    exact ⟨τ,H,5,start.append last,p,h6',eq,e.trans clean,by simp⟩
  | succ d ih =>
    by_cases small:xs.length=0
    · have h:xs=[]:=List.length_eq_zero_iff.mp small
      subst xs
      simp only [tree,List.length_nil,ite_true] at tape
      obtain ⟨s,start,at8,h6,_,e⟩:=fetchRow (C:=C) (I:=I) (H:=H) L atPc tape.row ptr zero
      rw [ite_eq_left rfl] at at8
      obtain ⟨τ,last,p,h6',clean⟩:=leaf (C:=C) (I:=I) (H:=H) L at8 fin (hi.down (by omega)) h6
      exact ⟨τ,H,5,start.append last,p,h6',eq,e.trans clean,by omega⟩
    let a:=xs.length/2
    have a1:a<xs.length:=by unfold a;omega
    obtain ⟨row,left,right⟩:=tape.root (by omega) size
    let mid:=xs[a]
    have h:xs[a]?=some mid:=List.getElem?_eq_getElem a1
    have mi:mid∈raw x lane sideBit:=subset (List.mem_of_getElem? h)
    have branch:=locate a h _ ord
    obtain ⟨s,Y,t,init,p,head,valid,e,fee⟩:=descend (C:=C) (I:=I) L atPc eq mi aa bb cc row ptr zero
      (by split <;> omega) (cells a mid h) (by omega) (hi.down (by omega))
    have z:index s 2=0:=(e.keep _ (hi.down (by omega)) (by decide) (by decide)).trans zero
    have a₁: index s 3=r₁ := (e.keep _ (hi.down (by omega)) (by decide) (by decide)).trans aa
    have a₂: index s 4=r₂ := (e.keep _ (hi.down (by omega)) (by decide) (by decide)).trans bb
    have a₃: index s 5=r₃ := (e.keep _ (hi.down (by omega)) (by decide) (by decide)).trans cc
    have use:=kept (by omega) hi cells e
    rw [Nat.pow_succ] at size
    rw [Nat.succ_mul]
    have lx:(xs.take a).length=a:=by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt a1)]
    have ly:(xs.drop (a+1)).length=xs.length-(a+1):=List.length_drop
    by_cases yes:dir up test mid=true
    · have addr:index s 7=base+6*(a+1):=by
        rw [head];unfold dir at yes
        cases up <;> cases t':test mid <;> simp [t',a] at yes ⊢ <;> contradiction
      have read:Loaded s (q+1+a+1) name (xs.drop (a+1)):=by
        rw [Nat.add_assoc (q+1) a 1];exact (parts use (a+1)).2
      obtain ⟨τ,Z,cost,run,pc',out,after,clean,pay⟩:=
        ih p valid a₁ a₂ a₃ (q:=q+1+a) (xs:=xs.drop (a+1))
          (by rw [ly];exact right.survives e) addr z (by omega)
          (hi.down (by omega)) read (by unfold a at *;omega)
          (fun _ mem=>subset (List.mem_of_mem_drop mem)) ord.drop
      rw [branch,ite_eq_left yes]
      exact ⟨τ,Z,t+cost,init.append run,pc',by omega,after,e.trans clean,by omega⟩
    have addr:index s 7=base+3:=by
      rw [head];unfold dir at yes
      cases up <;> cases t':test mid <;> simp [t'] at yes ⊢ <;> contradiction
    obtain ⟨τ,Z,cost,run,pc',out,after,clean,pay⟩:=
      ih p valid a₁ a₂ a₃ (q:=q) (xs:=xs.take a)
        (by rw [lx];exact left.survives e) addr z lo
        (hi.down (by omega)) (parts use a).1 (by unfold a at *;omega)
        (fun _ mem=>subset (List.mem_of_mem_take mem)) ord.take
    rw [branch,ite_eq_right yes]
    exact ⟨τ,Z,t+cost,init.append run,pc',out,after,e.trans clean,by omega⟩

#print axioms boundary
end Clock.Cuts
end WordAudit



