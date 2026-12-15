import WordAuditResident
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

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


def fill (pc stop:Nat) : List Code :=
  [.ordinary (.le (.reg 22) (.reg 8) stop),
   .ordinary (.mov (.ptr 8) (.ptr 21)),.ordinary (.inc (.reg 8) (.reg 8)),.ordinary (.jump pc)]

def filled (σ:State b f) (pc:Nat) :=
  go (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 (index σ 8+1)) pc

theorem fill_once (L:Lines b pc (fill pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:22<index σ 8) (more:index σ 8<index σ 22) (source:labelAt σ (.ptr 21)=name i) :
    Run C I prog ⟨σ,H⟩ (.step ⟨filled σ pc,H⟩) 4 ∧ Done σ (filled σ pc) pc 1 name [i] := by
  have room:Small b (pc+4):=L.cap
  have hi:Small b (index σ 8+1):=(inside σ 22).down more
  have s8:Small b 8:=hi.down (by omega)
  have write:Small b (labelAt σ (.ptr 21)):=(σ.ix _).isLt
  let a:=next σ
  let u:=si a (.ptr 8) (labelAt a (.ptr 21))
  let v:=set u 8 (index σ 8+1)
  have p1:a.pc.val=pc+1:=nextpc atPc (room.down (by omega))
  have p2:u.pc.val=pc+2:=nextpc p1 (room.down (by omega))
  have p3:v.pc.val=pc+3:=setpc p2 (room.down (by omega))
  have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨a,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 22) (.reg 8) stop) (show 0<4 by decide) atPc rfl ?_
    change Next.step (if index σ 22≤index σ 8 then _ else _)=_
    rw [ite_eq_right (by omega)]
  have e1:WordRAM.Native.Tick C I prog ⟨a,H⟩ (.step ⟨u,H⟩) 1:=
    L.issue (i:=1) (op:=.mov (.ptr 8) (.ptr 21)) (show 1<4 by decide) p1 rfl rfl
  have e2:WordRAM.Native.Tick C I prog ⟨u,H⟩ (.step ⟨v,H⟩) 1:=by
    refine L.issue (i:=2) (op:=.inc (.reg 8) (.reg 8)) (show 2<4 by decide) p2 rfl ?_
    change Next.step (set u 8 (index u 8+1))=Next.step (set u 8 (index σ 8+1))
    have eq:index u 8=index σ 8:=by
      change index (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8=_
      rw [cell s8 write,ite_eq_right (by omega)]
    rw [eq]
  have e3:WordRAM.Native.Tick C I prog ⟨v,H⟩ (.step ⟨filled σ pc,H⟩) 1:=
    L.issue (i:=3) (op:=.jump pc) (show 3<4 by decide) p3 rfl rfl
  refine ⟨.more e0 (.more e1 (.more e2 (.one e3))),idx_eq (room.down (by omega)),
    ?_,set_ok hi,?_,rfl,rfl⟩
  · intro d j hit
    cases d with
    | zero=>
      have same:i=j:=Option.some.inj hit
      subst j
      change index (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 _) (index σ 8)=_
      rw [Probe.set_index (inside σ 8) s8 (by omega),cell (inside σ 8) write,
        ite_eq_left rfl,source]
    | succ=>simp at hit
  intro j sj _ _ nz off
  change index (set (si σ (.ptr 8) (labelAt σ (.ptr 21))) 8 _) j=_
  rw [Probe.set_index sj s8 nz,cell sj write,ite_eq_right (by omega)]

theorem combine {υ:State b f} {mid n':Nat} (lo:10<index σ 8)
    (first:Done σ τ mid xs.length name xs) (second:Done τ υ stop n' name ys)
    (room:Small b (index σ 8+xs.length+n')) :
    Done σ υ stop (xs.length+n') name (xs++ys) := by
  have eq:=first.consumed
  refine ⟨second.endPC,?_,by rw [second.consumed,eq,Nat.add_assoc],?_,
    second.matrix.trans first.matrix, second.result.trans first.result⟩
  · intro j i hit
    by_cases old:j<xs.length
    · rw [List.getElem?_append_left old] at hit
      exact (second.keep _ (room.down (by omega)) (by omega) (by omega) (by omega)
        (by omega)).trans (first.output _ _ hit)
    rw [List.getElem?_append_right (by omega)] at hit
    rw [show index σ 8+j=index τ 8+(j-xs.length) by omega]
    exact second.output _ _ hit
  intro j sj six seven eight off
  exact (second.keep j sj six seven eight (by omega)).trans
    (first.keep j sj six seven eight (by omega))

theorem fill_run (L:Lines b pc (fill pc stop) prog) (atPc:σ.pc.val=pc)
    (dest:Small b stop) (lo:22<index σ 21) (sep:index σ 21<index σ 8)
    (endpt:index σ 22=index σ 8+n) (seed:labelAt σ (.ptr 21)=name i) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (4*n+1) ∧
      Done σ τ stop n name (List.replicate n i) := by
  induction n generalizing σ with
  | zero=>
    have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨go σ stop,H⟩) 1:=by
      refine L.issue (i:=0) (op:=.le (.reg 22) (.reg 8) stop) (show 0<4 by decide) atPc rfl ?_
      change Next.step (if index σ 22≤index σ 8 then _ else _)=_
      rw [ite_eq_left (by omega)]
    exact ⟨_,.one e0,⟨idx_eq dest,by simp [Loaded],rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩⟩
  | succ n ih=>
    obtain ⟨run,done⟩:=fill_once (H:=H) (C:=C) (I:=I) L atPc (by omega) (by omega) seed
    have cap:Small b 22:=(inside σ 21).down (by omega)
    have same:=done.keep 21 (cap.down (by decide)) (by decide) (by decide) (by decide) (by omega)
    have last:=done.keep 22 cap (by decide) (by decide) (by decide) (by omega)
    have ptr:=done.keep _ (inside σ 21) (by omega) (by omega) (by omega) (by omega)
    have next:labelAt (filled σ pc) (.ptr 21)=name i:=by
      rw [value] at seed ⊢
      rw [same,ptr,seed]
    have used:=done.consumed
    obtain ⟨τ,tail,q⟩:=ih done.endPC (by omega) (by omega) (by omega) next
    rw [show 4*(n+1)+1=4+(4*n+1) by omega,List.replicate_succ]
    have both:=combine (σ:=σ) (xs:=[i]) (by omega) done q ((inside σ 22).down
      (by rw [List.length_singleton];omega))
    rw [List.length_singleton,Nat.add_comm 1] at both
    exact ⟨τ,run.append tail,both⟩

theorem promote (L:Lines b pc (fill pc stop) prog) (dest:Small b stop)
    (filtered:Done σ τ pc xs.length name xs) (nonempty:0<xs.length)
    (lo:22<index σ 8) (pos:index σ 21=index σ 8)
    (endpt:index σ 22=index σ 8+n) (bound:xs.length≤n) :
    ∃υ ys cost,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) cost ∧ ys.length=n ∧
      (∀i,i∈ys ↔ i∈xs) ∧ Done σ υ stop ys.length name ys ∧ cost≤4*n+1 := by
  let i:=xs[0]
  have live:i∈xs:=List.getElem_mem nonempty
  have raw:=filtered.output 0 i (List.getElem?_eq_getElem nonempty)
  have lim:=filtered.consumed
  have s22:Small b 22:=(inside σ 8).down (by omega)
  have same:=filtered.keep 21 (s22.down (by decide)) (by decide) (by decide) (by decide) (by omega)
  have hi:=filtered.keep 22 s22 (by decide) (by decide) (by decide) (by omega)
  have seed:labelAt τ (.ptr 21)=name i:=by rw [value,same,pos];exact raw
  obtain ⟨υ,run,next⟩:=fill_run (H:=H) (C:=C) (I:=I) (n:=n-xs.length) L filtered.endPC dest
    (by omega) (by omega) (by omega) seed
  have both:=combine (σ:=σ) (by omega) filtered next ((inside σ 22).down (by omega))
  refine ⟨υ,xs++List.replicate (n-xs.length) i,_,run,?_,?_,?_,by omega⟩
  · rw [List.length_append,List.length_replicate];omega
  · intro j
    rw [List.mem_append,List.mem_replicate]
    exact ⟨fun hit=>hit.elim id (fun h=>by rw [h.2];exact live),.inl⟩
  rw [List.length_append,List.length_replicate]
  exact both

theorem page_live (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (page:Page x name top j c mem) : 0<(chosen x j).length:=by
  have d:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have hit:x.book.tip j∈chosen x j:=by
    apply List.mem_filter.mpr
    have on:x.book.sets j (x.book.tip j)=true:=(d.both mj).1
    exact ⟨page.head,by simp [on]⟩
  exact List.length_pos_of_mem hit

#print axioms page_live
#print axioms promote
#print axioms fill_run
end Foreign.Select
end WordAudit
