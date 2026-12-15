import WordClockStripStep
namespace WordRAM.FieldCPU.Repair.Reseat.Strip
open Ordinary Native ParityCode ParityMachine Native.Probe WordAudit.Clock
open WordAudit.Clock.Merge (value inside)
open Cycle (loc)
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b} 
    {xs:List Nat} {names labels color J:Nat→Nat}

open WordClockJump (Link)
variable {heads:Nat→Nat}

def Safe (σ τ:State b f) (line endAt:Nat):Prop:=
  (∀i,Small b i→i≠10→i≠11→i≠12→i≠13→i≠19→i≠20→i≠22→
    (i<line ∨ endAt≤i)→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out

theorem Safe.trans {e:Nat} (a:Safe σ τ line e) (d:Safe τ υ line e):Safe σ υ line e:=
  ⟨fun i h l m p q r t x y=>(d.1 i h l m p q r t x y).trans (a.1 i h l m p q r t x y),
  d.2.1.trans a.2.1,d.2.2.trans a.2.2⟩

structure Portion (σ:State b f) (line p:Nat) (xs:List Nat) (names color J:Nat→Nat):Prop where
  lo:23<line
  hi:Small b (loc line xs.length)
  size:p≤xs.length
  cells:∀z i,p≤z→xs[z]?=some i→
    index σ (loc line z)=color i ∧
    index σ (loc line z+1)=loc line (J z) ∧
    index σ (loc line z+2)=names i ∧ Link xs color (color i) z (J z)

theorem Portion.next (g:Portion σ line (p+1) xs names color J) (m:xs[p]?=some i) :
    ∃j,Link xs color (color i) p j ∧
      (if loc line (p+1)<loc line xs.length ∧ index σ (loc line (p+1))=color i then
        index σ (loc line (p+1)+1) else loc line (p+1))=loc line j:=by
  have sz:=g.size
  cases e:xs[p+1]? with
  | none=>
    have endAt:p+1=xs.length:=by have:=List.getElem?_eq_none_iff.mp e;omega
    refine ⟨p+1,WordClockJump.back m rfl (WordClockJump.ends endAt),?_⟩
    simp [endAt]
  | some v=>
    have small:loc line (p+1)<loc line xs.length:=by
      have:=(List.getElem?_eq_some_iff.mp e).choose;unfold loc;omega
    obtain ⟨a,b,_,d⟩:=g.cells _ _ (Nat.le_refl _) e
    rw [a,b]
    by_cases eq:color v=color i
    · rw [eq] at d
      exact ⟨_,WordClockJump.back m rfl d,ite_eq_left ⟨small,eq⟩⟩
    exact ⟨_,WordClockJump.back m rfl (WordClockJump.aim e eq),ite_eq_right (fun t=>eq t.2)⟩

theorem Portion.update (g:Portion σ line (p+1) xs names color J) (m:xs[p]?=some i)
    (w:Wrote σ τ k (loc line p) (names i) (color i)
      (if loc line p+3<loc line xs.length ∧ index σ (loc line p+3)=color i then
        index σ (loc line p+3+1) else loc line p+3)):
    (∃J',Portion τ line p xs names color J') ∧ Safe σ τ line (loc line xs.length):=by
  have edge:loc line p+3=loc line (p+1):=by unfold loc;omega
  rw [edge] at w
  obtain ⟨j,l,h⟩:=g.next m
  rw [h] at w
  have lo:=g.lo;have hi:=g.hi;have sz:=g.size
  refine ⟨⟨fun t=>if t=p then j else J t,g.lo,g.hi,by omega,?_⟩,?_,w.data,w.out⟩
  · intro z v ge e
    by_cases eq:z=p
    · subst z;rw [m] at e;obtain rfl:=Option.some.inj e
      simp only [ite_true]
      exact ⟨w.block,w.jump,w.name,l⟩
    have lt:=(List.getElem?_eq_some_iff.mp e).choose
    simp only [ite_eq_right eq]
    obtain ⟨a,b,c,d⟩:=g.cells z v (by omega) e
    unfold loc at hi
    have stay (t:Nat) (left:loc line z≤t) (right:t≤loc line z+2):index τ t=index σ t:=by
      apply w.keep _ (hi.down ?_)
      all_goals simp only [loc] at left right ⊢ <;> omega
    exact ⟨(stay _ (Nat.le_refl _) (Nat.le_add_right _ _)).trans a,
      (stay _ (by omega) (by omega)).trans b,(stay _ (by omega) (by omega)).trans c,d⟩
  · intro t h a b c d e f j y
    exact w.keep _ h a b c d e f j (by unfold loc at y ⊢;omega)

#print axioms Portion.update
end WordRAM.FieldCPU.Repair.Reseat.Strip
