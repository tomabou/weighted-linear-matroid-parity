import WordAuditWriter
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

namespace Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

def key (n:Nat) (tag:Nat→Nat→Int) (i:Nat):=grade n (tag i)
def side (n:Nat) (tag:Nat→Nat→Int) (i v:Nat) :=
  if key n tag i≤key n tag v then 6 else 7

theorem live (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (r:index σ 7<index σ 10) :
    Run C I prog ⟨σ,H⟩ (.step ⟨next (next σ),H⟩) 2 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_right (Nat.not_le_of_gt l)] at e
  have f:=tick₁ (H:=H) (C:=C) (I:=I) L (nextpc atPc (lim.down (by omega)))
  have test:¬index (next σ) 10≤index (next σ) 7:=Nat.not_le_of_gt r
  rw [ite_eq_right test] at f
  exact .more e (.one f)

theorem contest (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (rgt:index σ 7<index σ 10) (cap:10<index σ 8)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (mv:v∈chosen x j)
    (li:labelAt σ (.ptr 6)=name i) (lv:labelAt σ (.ptr 7)=name v) :
    ∃H' t,Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ (side (grand u) tag i v) pc,H'⟩) t ∧
      Equipped x j H' name tag mapping c top m r w (grand u) V saved ∧ t≤45+queryCost r w 2 := by
  have lim:Small b (pc+15):=L.cap
  let a:=next (next σ)
  have t2:a.pc.val=pc+2:=nextpc (nextpc atPc (lim.down (by omega))) (lim.down (by omega))
  have t3:(next a).pc.val=pc+3:=nextpc t2 (lim.down (by omega))
  have t4:(next (next a)).pc.val=pc+4:=nextpc t3 (lim.down (by omega))
  have t5:(next (next (next a))).pc.val=pc+5:=nextpc t4 (lim.down (by omega))
  have t6:(next (next (next (next a)))).pc.val=pc+6:=nextpc t5 (lim.down (by omega))
  obtain ⟨Y,n,go',stable,fee⟩:=short_run (C:=C) (I:=I) (prog:=prog) (σ:=a) eq src mi mv li lv (pc+11)
    (by unfold WordRAM.Native.fetch;rw [t2,L.line 2 (show 2<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t3,L.line 3 (show 3<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t4,L.line 4 (show 4<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t5,L.line 5 (show 5<15 by decide)];rfl)
  have e:= (live L atPc l rgt).append go'
  by_cases yes:key (grand u) tag i≤key (grand u) tag v
  · rw [side,ite_eq_left yes]
    unfold key at yes
    rw [ite_eq_left yes] at e
    exact ⟨Y,_,push_ready (src:=6) L e cap (.inl rfl),stable,by omega⟩
  rw [side,ite_eq_right yes]
  unfold key at yes
  rw [ite_eq_right yes] at e
  let τ:=next (next (next (next a)))
  have f:=tick₆ (H:=Y) (C:=C) (I:=I) (σ:=τ) L t6
  have test:¬index τ 10≤index τ 7:=Nat.not_le_of_gt rgt
  rw [ite_eq_right test] at f
  have id:next τ=go σ (cellPC 7 pc):=stepEq (nextpc t6 (lim.down (by omega))) rfl rfl rfl
  rw [id] at f
  exact ⟨Y,_,push_ready (src:=7) L (e.append (.one f)) cap (.inr rfl),stable,by omega⟩


def Loaded (σ:State b f) (pos:Nat) (name:Nat→Nat) (xs:List Nat) :=
  ∀d i,xs[d]?=some i→index σ (pos+d)=name i

structure Deck (σ:State b f) (s:Nat) (name:Nat→Nat) (xs:List Nat) (n:Nat) : Prop where
  base:10<index σ s
  stop:index σ s+xs.length=index σ (s+3)
  guard:index σ s+xs.length≤index σ 8 ∨ index σ 8+n≤index σ s
  contents:Loaded σ (index σ s) name xs

structure Step (σ τ:State b f) (src pc i:Nat) : Prop where
  head:τ.pc.val=pc
  srcOK:src=6 ∨ src=7
  ptr:∀s,s=6 ∨ s=7→index τ s=index σ s+(if s=src then 1 else 0)
  moved:index τ 8=index σ 8+1
  fresh:index τ (index σ 8)=i
  keep:∀d,Small b d→d≠6→d≠7→d≠8→d≠index σ 8→index τ d=index σ d
  matrix:τ.data=σ.data
  output:τ.out=σ.out

theorem written (hpc:Small b pc) (cap:10<index σ 8) (chosen:src=6 ∨ src=7)
    (s:Small b (index σ src+1)) (d:Small b (index σ 8+1)) (slot:labelAt σ (.ptr src)=i) :
    Step σ (pushed σ src pc) src pc i := by
  have get:=fun j h=>cells (pc:=pc) (i:=j) cap chosen s d h
  refine ⟨idx_eq hpc,chosen,?_,?_,?_,?_,rfl,rfl⟩
  · intro t ht
    rw [get t (d.down (by omega))]
    rw [ite_eq_right (show t≠8 by omega)]
    by_cases same:t=src
    · subst t;simp
    simp [same,show t≠index σ 8 by omega]
  · rw [get 8 (d.down (by omega)),ite_eq_left rfl]
  · rw [get _ (inside σ 8),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,slot]
  intro j hj h6 h7 h8 no
  rw [get j hj,ite_eq_right h8,ite_eq_right (by omega),ite_eq_right no]

theorem Deck.head (D:Deck σ src name (i::xs) d) :
    labelAt σ (.ptr src)=name i := by
  rw [value];exact D.contents 0 i rfl

theorem Deck.small (D:Deck σ src name (i::xs) d) :
    Small b (index σ src+1) := by
  have s:=D.stop
  rw [List.length_cons] at s
  exact (inside σ (src+3)).down (by omega)

theorem Deck.advance {s:Nat} (old:Deck σ s name xs (d+1)) (ok:s=6 ∨ s=7)
    (h:Step σ τ src pc i) (out:10<index σ 8)
    (split:xs=(xs.take (if s=src then 1 else 0))++ys)
    (len:xs.length=ys.length+(if s=src then 1 else 0)) :
    Deck τ s name ys d := by
  let a:=if s=src then 1 else 0
  have stop:=old.stop
  have base:=old.base
  have bound:Small b (index σ s+xs.length):=by rw [stop];exact inside _ _
  have cap:=h.ptr s ok
  have no:=old.guard
  have back:index τ (s+3)=index σ (s+3):=
    h.keep _ ((inside σ 8).down (by omega)) (by omega) (by omega) (by omega) (by omega)
  have next:=h.moved
  refine ⟨by omega,by omega,by omega,?_⟩
  intro q j hit
  have lt:q<ys.length:=(List.getElem?_eq_some_iff.mp hit).choose
  have la:(xs.take a).length=a:=by rw [List.length_take];unfold a;omega
  have touch:xs[a+q]?=some j:=by
    rw [split,List.getElem?_append_right (by change (xs.take a).length ≤ _;omega)]
    change ys[a+q-(xs.take a).length]?=some j
    rw [la,Nat.add_sub_cancel_left];exact hit
  have read:=old.contents _ _ touch
  change index τ (index τ s+q)=_
  have eq:index τ s+q=index σ s+(a+q):=by unfold a;omega
  rw [eq,h.keep _ (bound.down (by unfold a;omega)) (by omega) (by omega)
    (by omega) (by unfold a;omega)]
  exact read


structure Done (σ τ:State b f) (done n:Nat) (name:Nat→Nat) (out:List Nat) : Prop where
  endPC:τ.pc.val=done
  output:Loaded τ (index σ 8) name out
  consumed:index τ 8=index σ 8+n
  keep:∀d,Small b d→d≠6→d≠7→d≠8→(d<index σ 8 ∨ index σ 8+n≤d)→index τ d=index σ d
  matrix:τ.data=σ.data
  result:τ.out=σ.out

theorem Done.extend {υ:State b f}
    (s:Step σ τ src pc (name i)) (cap:10<index σ 8)
    (r:Done τ υ done d name xs) : Done σ υ done (d+1) name (i::xs) := by
  have e:=s.moved
  refine ⟨r.endPC,?_,by have:=r.consumed;omega,?_,r.matrix.trans s.matrix,r.result.trans s.output⟩
  · intro q j hit
    cases q with
    | zero =>
      have eq:i=j:=Option.some.inj hit
      subst j
      exact (r.keep _ (inside σ 8) (by omega) (by omega) (by omega) (by omega)).trans s.fresh
    | succ q =>
      have held:=r.output q j hit
      rwa [show index σ 8+(q+1)=index τ 8+q by omega]
  intro z small six seven eight off
  exact (r.keep z small six seven eight (by omega)).trans (s.keep z small six seven eight (by omega))

theorem Deck.either (p:Deck σ src name xs d) :
    (xs=[] ∧ index σ (src+3)≤index σ src) ∨
    (xs≠[] ∧ index σ src<index σ (src+3)) := by
  have e:=p.stop
  cases xs with
  | nil => exact .inl ⟨rfl,by simp at e;omega⟩
  | cons => exact .inr ⟨List.cons_ne_nil _ _,by rw [List.length_cons] at e;omega⟩

#print axioms Done.extend
#print axioms Deck.advance
#print axioms contest
end Foreign.Merge
end WordAudit
