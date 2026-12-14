import PortSignedCapDeck
import PortSignedCapClock

/-! Fully executed eligible-cut filter and minimum clock. Logical descriptor
truth is the usual representation invariant; no callback selects the winner. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x y : Ctrl F P} {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {qslot : Nat→Nat} {ks : List Nat}

theorem streamRaw (x : Ctrl F P) (p m : Nat) :
    stream x p m=(rawDeck x p m).map (reify x) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [stream,rawDeck,List.map_cons,ih]
    rfl

theorem streamEntries (r : rawDeck y (x.index 87) ks.length =
    ks.map (fun k=>if w.falling a mark k then qslot k else 0))
    (good : ∀ k∈ks,100≤qslot k ∧ key y (qslot k)=w.q k) :
    stream y (x.index 87) ks.length=ks.map (entry (w.falling a mark) w.q qslot) := by
  rw [streamRaw,r,List.map_map]
  apply List.map_congr_left
  intro k hk
  have m := good k hk
  cases e : w.falling a mark k with
  | false => simp [Function.comp_def,reify,entry,e]
  | true =>
    have ne : qslot k≠0 := by omega
    simp [Function.comp_def,reify,entry,e,ne,m.2]

structure Pack (x : Ctrl F P) (w : Books P) (a : Desk F P)
    (mark : Nat→Option Nat) (n R : Nat) (slot : Nat→Nat) : Prop where
  deck : Deck w a mark n R slot w.cs.reverse x
  begin : x.index 83=x.index 87
  finish : x.index 84=x.index 83+w.cs.length
  dest : 100≤x.index 85
  separate : x.index 85<x.index 83 ∨ x.index 84≤x.index 85
  empty : x.index (x.index 85)=0
  slots : ∀ k∈w.cs,100≤slot k ∧ key x (slot k)=w.q k ∧ x.index (slot k+2)=k ∧
    slot k+2≠x.index 85 ∧ (slot k+2<x.index 83 ∨ x.index 84≤slot k+2)

def publicIndex (x : Ctrl F P) (j : Nat) : Prop :=
  (j<75 ∨ 88<j) ∧ j≠x.index 85 ∧ (j<x.index 83 ∨ x.index 84≤j)

def pipeline := capDeck ;;ₚ scan

theorem pipelineRun (h : Pack x w a mark n R qslot) (net : PortChart.Exit.Network u a mark w) :
    ∃ v y,Runs sc u pipeline x y (53*w.cs.length+2) ∧
      Selected v y w a mark qslot ∧ y.index 85=x.index 85 ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨v,rx,V,stream⟩ := deckRun (sc:=sc) h.deck net
  have a₁ := V.anchors 83 (by decide) (by decide)
  have a₂ := V.anchors 84 (by decide) (by decide)
  have a₃ := V.anchors 85 (by decide) (by decide)
  have len : w.cs.reverse.length=w.cs.length := List.length_reverse
  have deck : 100≤v.index 83 := by rw [a₁,h.begin];exact h.deck.d
  have ord : PortSignedCap.stream v (v.index 83) w.cs.length =
      w.cs.reverse.map (entry (w.falling a mark) w.q qslot) := by
    rw [a₁,h.begin,←len]
    exact streamEntries stream (fun k hk=>by
      have p := h.slots k (List.mem_reverse.mp hk)
      exact ⟨p.1,by unfold key at *; rw [V.val]; exact p.2.1⟩)
  have sep : v.index 85<v.index 83 ∨ v.index 84≤v.index 85 := by rw [a₁,a₂,a₃];exact h.separate
  have empty : v.index (v.index 85)=0 := by
    rw [a₃,V.keep _ (.inr (by have := h.dest;omega)),h.empty]
    rw [len,←h.begin,←h.finish]
    exact h.separate
  have P : Prepared v w a mark qslot := by
    refine ⟨deck,a₃.symm ▸ h.dest,by rw [a₁,a₂,h.finish],sep,empty,ord,?_,?_⟩
    · intro k hk
      have h' := h.slots k hk
      rw [V.keep _ (.inr (by have := h'.1;omega))]
      · exact h'.2.2.1
      · rw [len,←h.begin,←h.finish]
        exact h'.2.2.2.2
    · intro k hk
      have h' := h.slots k hk
      exact ⟨h'.1,by rw [a₃];exact h'.2.2.2.1⟩
  obtain ⟨y,ry,S⟩ := exactCap (sc:=sc) (u:=u) P
  -- Preserve the destination register through the scan via its explicit frame.
  have dst : y.index 85=v.index 85 := S.dst
  refine ⟨v,y,(rx.seq ry).mono (by rw [len];omega),S,dst.trans a₃,?_,
    S.values.trans V.val,S.field.trans V.field,S.result.trans V.res⟩
  intro j pub
  obtain ⟨g,d,e⟩ := pub
  refine (S.fixed j (g.imp_right (by omega)) (by rw [a₃];exact d)).trans ?_
  apply V.keep j (g.imp_right (by omega))
  rwa [len,←h.begin,←h.finish]

#print axioms pipelineRun

def signedCap := pipeline ;;ₚ clock

theorem signedCapRun (h : Pack x w a mark n R qslot) (net : PortChart.Exit.Network u a mark w) :
    ∃ y,Runs sc u signedCap x y (53*w.cs.length+11) ∧
      clockRead y=w.cap a mark ∧
      (w.winner a mark=none→y.index (x.index 85)=0) ∧
      (∀ k,w.winner a mark=some k→
        y.index (x.index 85)=qslot k ∧ y.index (qslot k+2)=k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ j,j≠8→j≠9→y.value j=x.value j) ∧
      y.field=x.field ∧ y.result=x.result := by
  obtain ⟨v,z,r,sel,dst,frame,V,f,rr⟩ := pipelineRun (sc:=sc) h net
  have prior := sel.dst
  have hi (hz : z.index (z.index 85)≠0) : 100≤z.index (z.index 85) := by
    cases win : w.winner a mark with
    | none =>
      exact False.elim (hz (prior ▸ sel.none win))
    | some k =>
      have a := (sel.some k win).1
      have m := w.won win
      rw [prior,a]
      exact (h.slots k m.1).1
  obtain ⟨y,step,out,keep,val,f',r'⟩ := clockRun (sc:=sc) (u:=u) hi
  have same : y.index (x.index 85)=z.index (v.index 85) := by
    rw [keep _ (.inr (by have := h.dest;omega)),←dst,prior]
  refine ⟨y,(r.seq step).mono (by omega),?_,fun win=>same.trans (sel.none win),?_,
    fun j h=>(keep j (h.1.imp_right (by omega))).trans (frame j h),
    fun j l h=>(val j l h).trans (congrFun V j),f'.trans f,r'.trans rr⟩
  · rw [out,prior]
    exact sel.timed
  · intro k win
    have p := sel.some k win
    have m := w.won win
    exact ⟨same.trans p.1,(keep _ (.inr (by have := (h.slots k m.1).1;omega))).trans p.2.1⟩

#print axioms signedCapRun
end PortSignedCap
