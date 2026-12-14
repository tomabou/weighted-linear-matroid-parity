import PortSignedCapDeck
import PortSignedCapRenew

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books Network Ports velocity)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6600000
set_option maxRecDepth 7200

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x y : Ctrl F P} {w : Books P} {a : Desk F P} {mark : Nat→Option Nat} {δ : Lex P}
  {n R : Nat} {slot : Nat→Nat} {ks : List Nat}

def priceWalk : List Atom := [.inc 86,.inc 86,.inc 86,.inc 86]
def priceTurn : Cmd := renewCard ;;ₚ block priceWalk
def priceDeck : Cmd := PortChart.loop (.le 88 86) priceTurn

def exclude (q j : Nat) : Prop := j≠q ∧ j≠q+1

structure Want (x : Ctrl F P) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (δ : Lex P) (n R : Nat) (slot : Nat→Nat) (ks : List Nat) : Prop where
  start : 100≤x.index 86
  stop : x.index 88=x.index 86+4*ks.length
  refs : ∀ i (hm : i<ks.length),
    Card x w a mark n R (x.index 86+4*i) (slot ks[i]) ks[i]
  high : ∀ k∈ks,100≤slot k
  vals : ∀ k∈ks,key x (slot k)=w.q k
  words : PortRole.Words n R x a
  step : key x 10=δ
  belong : ∀ k∈ks,k∈w.cs
  separate : ks.Pairwise (fun l r=>exclude (slot l) (slot r) ∧ exclude (slot l) (slot r+1))

structure Written (x y : Ctrl F P) (w : Books P) (a : Desk F P)
    (mark : Nat→Option Nat) (δ : Lex P) (slot : Nat→Nat) (ks : List Nat) : Prop where
  cursor : y.index 86=x.index 86+4*ks.length
  indices : ∀ j,j<75 ∨ 82<j→j≠86→y.index j=x.index j
  vals : ∀ k∈ks,key y (slot k)=(w.tick a mark δ).q k
  untouched : ∀ j,(∀ k∈ks,exclude (slot k) j)→y.value j=x.value j
  field : y.field=x.field
  result : y.result=x.result

theorem priceDeckRun (d : Want x w a mark δ n R slot ks)
    (net : Network u a mark w) (ports : Ports a mark w) :
    ∃ y,Runs sc u priceDeck x y (34*ks.length+1) ∧ Written x y w a mark δ slot ks := by
  induction ks generalizing x with
  | nil =>
    have t : test x (.le 88 86) := by
      change x.index 88≤x.index 86
      simpa using Nat.le_of_eq d.stop
    exact ⟨x,Runs.stop sc u t _,⟨by simp,fun _ _ _=>rfl,
      fun _ m=>False.elim (List.not_mem_nil m),fun _ _=>rfl,rfl,rfl⟩⟩
  | cons k ks ih =>
    have t : ¬test x (.le 88 86) := by
      change ¬x.index 88≤x.index 86
      rw [d.stop,List.length_cons]
      omega
    have km : k∈k::ks := List.mem_cons_self
    have card : Card x w a mark n R (x.index 86) (slot k) k := d.refs 0 (by simp)
    obtain ⟨z,exec,upd⟩ := card.renew (sc:=sc) (u:=u) n R _ _
      rfl (d.high _ km) (d.vals _ km) d.step d.words net ports (d.belong _ km)
    let m := after sc z priceWalk
    have prev : z.index 86=x.index 86 := upd.idx _ (.inr (by decide))
    have P : m.index 86=x.index 86+4 := by simp [m,priceWalk,after,act,setI,put,prev]
    have G : m.value=z.value := rfl
    have Z (j : Nat) (h : j<75 ∨ 82<j) (H : j≠86) : m.index j=x.index j := by
      simp [m,priceWalk,after,act,setI,put,H,upd.idx _ h]
    have high := d.high _ km
    have H : Want m w a mark δ n R slot ks := by
      refine ⟨by rw [P];have := d.start;omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [Z 88 (.inr (by decide)) (by decide),d.stop,P,List.length_cons]
        omega
      · intro i hi
        have eq : m.index 86+4*i=x.index 86+4*(i+1) := by omega
        rw [eq]
        let p := x.index 86+4*(i+1)
        have old : Card x w a mark n R p (slot ks[i]) ks[i] := d.refs (i+1) (by simp;omega)
        have pp (l : Nat) : m.index (p+l)=x.index (p+l) := by
          have v := old.low
          exact Z _ (.inr (by omega)) (by omega)
        have mk : m.index (x.index (p+1))=x.index (x.index (p+1)) := by
          have v := old.markCell
          exact Z _ (.inr (by omega)) (by omega)
        change Card m w a mark n R p (slot ks[i]) ks[i]
        refine ⟨old.low,old.gap,?_,?_,?_,?_,?_⟩
        · simpa using (pp 0).trans old.price
        · rw [pp 1];exact old.markCell
        · rw [pp 1,mk];exact old.marked
        · rw [pp 2];exact old.left
        · rw [pp 3];exact old.right
      · intro l lm;exact d.high _ (List.mem_cons_of_mem _ lm)
      · intro l lm
        obtain ⟨p,r⟩ := (List.pairwise_cons.mp d.separate).1 l lm
        rw [key,G,upd.val _ p.1 p.2,upd.val _ r.1 r.2]
        exact d.vals _ (List.mem_cons_of_mem _ lm)
      · intro i im
        have v := card.gap
        change m.index (roleAt n R i)=_
        have hi : 100≤roleAt n R i := by unfold roleAt;omega
        rw [Z _ (.inr (by omega)) (by omega)]
        exact d.words _ im
      · rw [key,G,upd.val 10 (by omega) (by omega),upd.val 11 (by omega) (by omega)]
        exact d.step
      · intro l lm;exact d.belong _ (List.mem_cons_of_mem _ lm)
      · exact (List.pairwise_cons.mp d.separate).2
    obtain ⟨y,rr,done⟩ := ih H
    have rv := Runs.again t (exec.seq (straight sc u z priceWalk)) rr
    refine ⟨y,rv.mono (by simp [priceWalk];omega),?_,?_,?_,?_,?_,?_⟩
    · rw [done.cursor,P,List.length_cons]
      omega
    · intro j l g
      exact (done.indices _ l g).trans (Z _ l g)
    · intro l lm
      rcases List.mem_cons.mp lm with eq|lm
      · subst l
        have e (j : Nat) (hj : j=slot k ∨ j=slot k+1) : ∀ l∈ks,exclude (slot l) j := by
          intro l hl
          obtain ⟨p,r⟩ := (List.pairwise_cons.mp d.separate).1 l hl
          unfold exclude at *
          omega
        rw [key,done.untouched _ (e _ (.inl rfl)),done.untouched _ (e _ (.inr rfl)),G]
        exact upd.charge
      · exact done.vals _ lm
    · intro j free
      have p := free k km
      exact (done.untouched _ (fun l lm=>free l (List.mem_cons_of_mem _ lm))).trans (upd.val _ p.1 p.2)
    · exact done.field.trans upd.field
    · exact done.result.trans upd.result

#print axioms priceDeckRun
end PortSignedCap
