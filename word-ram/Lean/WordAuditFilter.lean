import WordAuditSelect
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

namespace Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

theorem shrink (q:Deck σ 6 name (i::xs) (xs.length+1)) :
    Deck (omitOne σ pc) 6 name xs xs.length := by
  have low:=q.base
  have s:=q.stop
  rw [List.length_cons] at s
  rw [show 6+3=9 by rfl] at s
  have split:=q.guard
  rw [List.length_cons] at split
  have room:=q.small
  have sm:Small b 6:=room.down (by omega)
  have head:index (omitOne σ pc) 6=index σ 6+1:=set_ok room
  have same (j:Nat) (sj:Small b j) (ne:j≠6) : index (omitOne σ pc) j=index σ j:=
    Probe.set_index sj sm ne
  have stop:=same 9 (room.down (by omega)) (by decide)
  have dest:=same 8 (room.down (by omega)) (by decide)
  refine ⟨by rw [head];omega,by rw [head,stop];omega,by rw [head,dest];omega,?_⟩
  intro d j hit
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [head,show index σ 6+1+d=index σ 6+(d+1) by omega,
    same _ ((inside σ 9).down (by omega)) (by omega)]
  exact q.contents (d+1) j hit

theorem skipDone (low:10<index σ 6) (done:Done (omitOne σ pc) τ stop d name xs) :
    Done σ τ stop d name xs := by
  have small:Small b 6:=(inside σ 6).down (by omega)
  have same:index (omitOne σ pc) 8=index σ 8:=
    Probe.set_index ((inside σ 6).down (by omega)) small (by decide)
  refine ⟨done.endPC,by rw [←same];exact done.output,by rw [←same];exact done.consumed,
    ?_,done.matrix,done.result⟩
  intro i si s r t off
  exact (done.keep i si s r t (by rw [same];exact off)).trans
    (Probe.set_index si small s)

theorem prepare (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (h:Page x name top j c H.aux) (s:Regs H.env c)
    (resident:Deck σ 6 name xs xs.length) (sub:xs⊆axes x)
    (lo:10<index σ 8) (hi:Small b (index σ 8+xs.length)) :
    let ys:=xs.filter (active x j)
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Done σ τ stop ys.length name ys ∧ StableFile H Y ∧ cost≤31*xs.length+1 := by
  intro ys
  have cap:Small b (pc+9):=L.cap
  induction xs generalizing σ H with
  | nil=>
    have over:index σ 9≤index σ 6:=by have:=resident.stop; simp at this;omega
    have fin:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨go σ stop,H⟩) 1:=by
      refine L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) stop) (show 0<9 by decide) atPc rfl ?_
      change Next.step (if index σ 9≤index σ 6 then _ else _)=_
      rw [ite_eq_left over]
    exact ⟨_,_,_,.one fin,⟨idx_eq finish,by simp [Loaded,ys],rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      ⟨rfl,rfl,fun _ _=>rfl⟩,by decide⟩
  | cons i xs ih=>
    have lt:index σ 6<index σ 9:=by have:=resident.stop;rw [List.length_cons,show 6+3=9 by rfl] at this;omega
    have tail:xs⊆axes x:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    obtain ⟨cost,run,fee⟩:=judge (C:=C) (I:=I) L atPc h s (sub List.mem_cons_self) lt resident.head
    let Y:=selectAt H (name i)
    have after:Regs Y.env c:=⟨s.child,s.one,s.two,s.five,s.minus⟩
    rw [List.length_cons] at hi ⊢
    unfold ys
    rw [List.filter_cons]
    split
    next keep =>
      rw [ite_eq_left keep] at run
      have first:=store_ready (C:=C) (I:=I) (H:=Y) L lo
      have p:=written (pc:=pc) (cap.down (by omega)) lo (.inl rfl) resident.small
        (hi.down (by omega)) resident.head
      have next:=resident.advance (d:=xs.length) (ys:=xs) (.inl rfl) p lo rfl rfl
      have grew:=p.moved
      obtain ⟨τ,Z,t,rest,done,stable,pay⟩:=
        ih (H:=Y) p.head h after next tail (by omega) (hi.down (by omega))
      rw [List.length_cons]
      exact ⟨τ,Z,_,(run.append first).append rest,Done.extend p lo done,stable.thenSelect,by omega⟩
    next no =>
      rw [ite_eq_right no] at run
      have first:=omit_ready (C:=C) (I:=I) (H:=Y) (σ:=σ) L
      have small:Small b 6:=(inside σ 8).down (by omega)
      have same:index (omitOne σ pc) 8=index σ 8:=
        Probe.set_index ((inside σ 8).down (by omega)) small (by decide)
      have atHead:(omitOne σ pc).pc.val=pc:=idx_eq (cap.down (by omega))
      obtain ⟨τ,Z,t,rest,done,stable,pay⟩:=
        ih (H:=Y) atHead h after (shrink resident) tail (by omega) (hi.down (by omega))
      exact ⟨τ,Z,_,(run.append first).append rest,skipDone resident.base done,stable.thenSelect,by omega⟩

#print axioms prepare
end Foreign.Select
end WordAudit
