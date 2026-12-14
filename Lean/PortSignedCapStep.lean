import PortSignedCapPC
import PortSignedCapAll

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

def halveContact := block (PortChart.PriceBank.half (regs 10) (regs 10))
def halveCap := block (PortChart.PriceBank.half (regs 10) (regs 8))
def halveEvent := fork (.le 79 80) halveContact halveCap

structure Halved (x y : Ctrl F P) (δ : Lex P) : Prop where
  key : key y 10=δ
  keep : ∀ j,j≠10→j≠11→y.value j=x.value j
  idx : y.index=x.index
  field : y.field=x.field
  result : y.result=x.result

theorem halveContactRun :
    ∃ y,Runs sc u halveContact x y 2 ∧ Halved x y (half sc (contactTime x)) := by
  let code := PortChart.PriceBank.half (regs 10) (regs 10)
  refine ⟨after sc x code,straight sc u x code,?_,?_,rfl,rfl,rfl⟩
  · rfl
  · intro j h h'
    simp [code,PortChart.PriceBank.half,regs,Adr.atReg,after,act,setV,put,h,h']

theorem halveCapRun :
    ∃ y,Runs sc u halveCap x y 2 ∧ Halved x y (half sc (key x 8)) := by
  let code := PortChart.PriceBank.half (regs 10) (regs 8)
  refine ⟨after sc x code,straight sc u x code,?_,?_,rfl,rfl,rfl⟩
  · rfl
  · intro j h h'
    simp [code,PortChart.PriceBank.half,regs,Adr.atReg,after,act,setV,put,h,h']

theorem halveChosen {capFirst : Bool} {δ : Lex P} (zero : x.index 80=0) (kind : x.index 79=(if capFirst then 1 else 0))
    (date : if capFirst then clockRead x=some (δ+δ) else contactTime x=δ+δ) :
    ∃ y,Runs sc u halveEvent x y 4 ∧ Halved x y δ := by
  have cancel (v : Lex P) (hv : v=δ+δ) : half sc v=δ := by
    have h := ParityPrice.halves sc v
    rw [hv] at h
    grind
  by_cases cap : capFirst
  · have no : ¬test x (.le 79 80) := by simp [test,zero,kind,cap]
    obtain ⟨y,run,h⟩ := halveCapRun (sc:=sc) (u:=u) (x:=x)
    have match' : clockRead x=some (δ+δ) := by simpa [cap] using date
    have v : key x 8=δ+δ := by
      unfold clockRead at match'
      split at match'
      · contradiction
      · simpa [PortChart.PriceBank.read,regs,Adr.atReg,key] using match'
    exact ⟨y,Runs.no no run halveContact,cancel _ v ▸ h⟩
  have yes : test x (.le 79 80) := by simp [test,zero,kind,cap]
  obtain ⟨y,run,h⟩ := halveContactRun (sc:=sc) (u:=u) (x:=x)
  have v : contactTime x=δ+δ := by simpa [cap] using date
  exact ⟨y,(Runs.yes yes run halveCap).mono (by decide),cancel _ v ▸ h⟩

#print axioms halveChosen

section Run
open PortChart.Exit (Books Network Ports)
open ForestLine.Executable (Desk)
variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {slot : Nat→Nat} {δ : Lex P}

def resetCaps : List Atom := [.mov 86 89,.mov 88 90]
def adjustAll : Cmd :=
  signedRoute ;;ₚ block [.lit 80 0] ;;ₚ halveEvent ;;ₚ block resetCaps ;;ₚ priceDeck

def beforeContact (x : Ctrl F P) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat) :=
  takeBefore (w.cap a mark) (contactTime x)

structure BankSafe (x : Ctrl F P) (w : Books P) (a : Desk F P)
    (n R : Nat) (slot : Nat→Nat) : Prop where
  restoreStart : x.index 89=x.index 86
  restoreStop : x.index 90=x.index 88
  startLive : publicIndex x 89
  stopLive : publicIndex x 90
  descriptor : ∀ i,i<w.cs.reverse.length →
    ∀ l,l≤3→ x.index 86+4*i+l≠x.index 85
  marks : ∀ i,i<w.cs.reverse.length→
    x.index (x.index 86+4*i+1)≠x.index 85
  roles : ∀ i∈a.shelf.axes,roleAt n R i≠x.index 85
  roleFloor : 100≤PortRole.bank n R
  prices : w.cs.reverse.Pairwise
    (fun l r=>exclude (slot l) (slot r) ∧ exclude (slot l) (slot r+1))

theorem adjustAllRun (pack : Pack x w a mark n R slot) (safe : BankSafe x w a n R slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y,Runs sc u adjustAll x y (87*w.cs.length+29) ∧
      (∀ k∈w.cs,key y (slot k)=(w.tick a mark δ).q k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ k,w.winner a mark=some k→y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k) ∧
      y.field=x.field ∧ y.result=x.result := by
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
  let s := after sc v resetCaps
  have J (j : Nat) (g : publicIndex x j) : v.index j=x.index j := by
    rw [rate.idx]
    have ne : j≠80 := by have := g.1;omega
    exact (set_ne _ _ ne).trans (images _ g)
  have p : s.index 86=x.index 86 := by
    simp [s,resetCaps,after,act,setI,put,J 89 safe.startLive,safe.restoreStart]
  have q : s.index 88=x.index 88 := by
    simp [s,resetCaps,after,act,setI,put,J 90 safe.stopLive,safe.restoreStop]
  have I (j : Nat) (g : publicIndex x j) : s.index j=x.index j := by
    have h₈₆ : j≠86 := by have := g.1;omega
    have h₈₈ : j≠88 := by have := g.1;omega
    simp [s,resetCaps,after,act,setI,put,h₈₆,h₈₈,J j g]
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
    refine ⟨p.symm ▸ pack.deck.p,by rw [q,p,pack.deck.finish],?_,?_,?_,?_,rate.key,?_,safe.prices⟩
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
      · simpa using (sta 0 (by decide)).trans old.price
      · rw [sta 1 (by decide)];exact old.markCell
      · rw [sta 1 (by decide),mk _ rfl];exact old.marked
      · rw [sta 2 (by decide)];exact old.left
      · rw [sta 3 (by decide)];exact old.right
    · intro k km
      exact (pack.slots k (List.mem_reverse.mp km)).1
    · intro k km
      have h := pack.slots k (List.mem_reverse.mp km)
      have value : s.value=v.value := rfl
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
  have final := first.seq ((straight sc u z [.lit 80 0]).seq (move.seq ((straight sc u v resetCaps).seq last)))
  refine ⟨y,final.mono (by rw [lens];simp only [resetCaps,List.length_cons,List.length_nil];omega),fun k m=>out.vals k (List.mem_reverse.mpr m),?_,?_,
    out.field.trans (rate.field.trans F),out.result.trans (rate.result.trans T)⟩
  · intro j pub
    have lo := pub.1
    exact (out.indices j (lo.imp_right (by omega)) (by omega)).trans (I j pub)
  · have physical (j : Nat) (hi : 100≤j) : y.index j=z.index j := by
      have h₈₀ : j≠80 := by omega
      have h₈₆ : j≠86 := by omega
      have h₈₈ : j≠88 := by omega
      rw [out.indices j (.inr (by omega)) h₈₆]
      simp [s,resetCaps,after,act,setI,put,h₈₆,h₈₈,rate.idx,z',h₈₀]
    intro k win
    have p := pointer k win
    have m := w.won win
    have high := (pack.slots k m.1).1
    exact ⟨(physical _ pack.dest).trans p.1,(physical _ (by omega)).trans p.2⟩

end Run

#print axioms adjustAllRun
end PortSignedCap
