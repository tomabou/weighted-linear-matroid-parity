import PortSignedCapStep

/-! Capacity choice, halving, and the physical deck of all signed price
mutations: preserve the new amount at 10/11, and every other value outside
8..11 and the named two-word cap slots. No new premise on the tape. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs)
set_option maxHeartbeats 5200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x : Ctrl F P}

section Run
open PortChart.Exit (Books Network Ports)
open ForestLine.Executable (Desk)
variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {slot : Nat→Nat} {δ : Lex P}

/-- The variant used by a branching instruction remembers the outcome
in index 87, whose old role as output pointer is over before the renewals. -/
def resetBy (b : Bool) := if b then .mov 87 79 :: resetCaps else resetCaps
def adjustBy (b : Bool) : Cmd :=
  signedRoute ;;ₚ block [.lit 80 0] ;;ₚ halveEvent ;;ₚ block (resetBy b) ;;ₚ priceDeck

theorem adjustByRun (b : Bool) (pack : Pack x w a mark n R slot) (safe : BankSafe x w a n R slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y,Runs sc u (adjustBy b) x y (87*w.cs.length+29+b.toNat) ∧
      (∀ k∈w.cs,key y (slot k)=(w.tick a mark δ).q k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ k,w.winner a mark=some k→y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k) ∧
      key y 10=δ ∧ (∀ j,j<8∨12≤j→(∀ k∈w.cs,exclude (slot k) j)→y.value j=x.value j) ∧
      y.field=x.field ∧ y.result=x.result ∧
      (b=true→y.index 87=(if beforeContact x w a mark then 1 else 0)) := by
  obtain ⟨z,first,flag,cap,contact,pointer,images,weights,F,T⟩ :=
    signedRouteRun (sc:=sc) (u:=u) pack net
  let z' := setI z 80 0
  have zVal : z'.value=z.value := rfl
  have zzero : z'.index 80=0 := by simp [z',setI,put]
  have zflag : z'.index 79=(if beforeContact x w a mark then 1 else 0) := flag
  have d : if beforeContact x w a mark then clockRead z'=some (δ+δ)
      else contactTime z'=δ+δ := by
    change (if beforeContact x w a mark then clockRead z=some (δ+δ) else contactTime z=δ+δ)
    rw [cap,contact]
    exact date
  obtain ⟨v,move,rate⟩ := halveChosen (sc:=sc) (u:=u) zzero zflag d
  let s := after sc v (resetBy b)
  have sVal : s.value=v.value := by cases b <;>rfl
  have sFld : s.field=v.field := by cases b <;>rfl
  have sRes : s.result=v.result := by cases b <;>rfl
  have J (j : Nat) (g : publicIndex x j) : v.index j=x.index j := by
    rw [rate.idx]
    have ne : j≠80 := by have := g.1;omega
    exact (set_ne _ _ ne).trans (images _ g)
  have p : s.index 86=x.index 86 := by
    cases b <;>simp [s,resetBy,resetCaps,after,act,setI,put,J 89 safe.startLive,safe.restoreStart]
  have q : s.index 88=x.index 88 := by
    cases b <;>simp [s,resetBy,resetCaps,after,act,setI,put,J 90 safe.stopLive,safe.restoreStop]
  have I (j : Nat) (g : publicIndex x j) : s.index j=x.index j := by
    have h₈₆ : j≠86 := by have := g.1;omega
    have h₈₈ : j≠88 := by have := g.1;omega
    cases b <;>simp [s,resetBy,resetCaps,after,act,setI,put,h₈₆,h₈₈,show j≠87 by have := g.1;omega,J j g]
  have lens : w.cs.reverse.length=w.cs.length := List.length_reverse
  have outside (j : Nat) :
      (∀ v,x.index 87≤v→v<x.index 87+w.cs.reverse.length→v≠j) →
        j<x.index 83 ∨ x.index 84≤j := by
    intro h
    rw [pack.finish,pack.begin,←lens]
    by_cases d : j<x.index 87
    · exact .inl d
    by_cases hh : x.index 87+w.cs.reverse.length≤j
    · exact .inr hh
    exact False.elim (h j (by omega) (by omega) rfl)
  have need : Want s w a mark δ n R slot w.cs.reverse := by
    refine ⟨p.symm ▸ pack.deck.p,by rw [q,p,pack.deck.finish],?_,?_,?_,?_,by unfold key; rw [sVal]; exact rate.key,?_,safe.prices⟩
    · intro i il
      rw [p]
      let j := x.index 86+4*i
      have old := pack.deck.raw i il
      have sta (l : Nat) (lh : l≤3) : s.index (j+l)=x.index (j+l) := by
        have g := old.low
        apply I
        refine ⟨.inr (by change 100≤j at g;omega),safe.descriptor i il l lh,?_⟩
        apply outside
        intro v vl vh eq
        have b := pack.deck.apart i il v vl vh
        change v<j ∨ j+3<v at b
        omega
      have mk (j' : Nat) (e : j'=x.index (j+1)) : s.index j'=x.index j' := by
        subst j'
        have g := old.markCell
        apply I
        refine ⟨.inr (by change 100≤x.index (j+1) at g;omega),safe.marks i il,?_⟩
        exact outside _ (fun v l h=>pack.deck.marks i il v l h)
      change Card s w a mark n R j (slot w.cs.reverse[i]) w.cs.reverse[i]
      refine ⟨old.low,old.gap,?_,?_,?_,?_,?_⟩
      · simpa using! (sta 0 (by decide)).trans old.price
      · rw [sta 1 (by decide)];exact old.markCell
      · rw [sta 1 (by decide),mk _ rfl];exact old.marked
      · rw [sta 2 (by decide)];exact old.left
      · rw [sta 3 (by decide)];exact old.right
    · intro k km
      exact (pack.slots k (List.mem_reverse.mp km)).1
    · intro k km
      have h := pack.slots k (List.mem_reverse.mp km)
      have value := sVal
      unfold key
      rw [value,rate.keep _ (by have := h.1;omega) (by have := h.1;omega),
        rate.keep _ (by have := h.1;omega) (by have := h.1;omega),zVal,
        weights _ (by have := h.1;omega) (by have := h.1;omega),
        weights _ (by have := h.1;omega) (by have := h.1;omega)]
      exact h.2.1
    · intro i im
      have lo := safe.roleFloor
      change s.index (roleAt n R i)=_
      have low : 88<roleAt n R i := by unfold roleAt;omega
      rw [I _ ⟨.inr low,safe.roles i im,outside _ (fun j l u=>pack.deck.roles i im j l u)⟩]
      exact pack.deck.words i im
    · intro k km
      exact List.mem_reverse.mp km
  obtain ⟨y,last,out⟩ := priceDeckRun (sc:=sc) (u:=u) need net ports
  have final := first.seq ((straight sc u z [.lit 80 0]).seq (move.seq ((straight sc u v (resetBy b)).seq last)))
  refine ⟨y,final.mono (by rw [lens];cases b <;> simp [resetBy,resetCaps] <;>omega),fun k m=>out.vals k (List.mem_reverse.mpr m),?_,?_,
    ?_,?_,out.field.trans (sFld.trans (rate.field.trans F)),out.result.trans (sRes.trans (rate.result.trans T)),?_⟩
  · intro j pub
    have lo := pub.1
    exact (out.indices j (lo.imp_right (by omega)) (by omega)).trans (I j pub)
  · have physical (j : Nat) (hi : 100≤j) : y.index j=z.index j := by
      have h₈₀ : j≠80 := by omega
      have h₈₆ : j≠86 := by omega
      have h₈₈ : j≠88 := by omega
      rw [out.indices j (.inr (by omega)) h₈₆]
      cases b <;>simp [s,resetBy,resetCaps,after,act,setI,put,h₈₆,h₈₈,show j≠87 by omega,rate.idx,z',h₈₀]
    intro k win
    have p := pointer k win
    have m := w.won win
    have high := (pack.slots k m.1).1
    exact ⟨(physical _ pack.dest).trans p.1,(physical _ (by omega)).trans p.2⟩


  · have keep (j : Nat) (lo : j<100) : y.value j=s.value j := by
      apply out.untouched
      intro k km
      have l := (pack.slots k (List.mem_reverse.mp km)).1
      unfold exclude;omega
    change key y 10=_
    rw [show key y 10=key s 10 by unfold key;rw [keep _ (by decide),keep _ (by decide)]]
    exact need.step
  · intro j lo high
    have val := sVal
    rw [out.untouched j (fun k km=>high k (List.mem_reverse.mp km)),val,
      rate.keep _ (by omega) (by omega),zVal,weights _ (by omega) (by omega)]

  · intro eb
    subst b
    rw [out.indices _ (by decide) (by decide)]
    change v.index 79=_
    rw [rate.idx,zflag]

theorem adjustFullRun (pack : Pack x w a mark n R slot) (safe : BankSafe x w a n R slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y,Runs sc u adjustAll x y (87*w.cs.length+29) ∧
      (∀ k∈w.cs,key y (slot k)=(w.tick a mark δ).q k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ k,w.winner a mark=some k→y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k) ∧
      key y 10=δ ∧ (∀ j,j<8∨12≤j→(∀ k∈w.cs,exclude (slot k) j)→y.value j=x.value j) ∧
      y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,c,p,g,b,r,f,F,T,_⟩ := adjustByRun (sc:=sc) false pack safe net ports date
  exact ⟨y,c,p,g,b,r,f,F,T⟩

#print axioms adjustByRun
#print axioms adjustFullRun

end Run
end PortSignedCap
