import WordClockGatherPad
namespace WordAudit.Clock.Gather
open WordRAM WordRAM.Native WordRAM.Ordinary WordAudit.Foreign.Weave
open Squeeze (row)
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}

def pour:=read 10 6 ⋈ₛ emitAt 8 10 ⋈ₛ inc 8 ⋈ₛ inc 6
def spill:=Plot.loop 6 7 pour
def stock:=clear 10 ⋈ₛ spill ⋈ₛ Plot.test 8 21 (copy 8 13) closing

theorem pourAt (lo:22<s 8) (_gap:s 8<s 6):
    ∃u,Paint pour s u 4 ∧ u 6=s 6+1 ∧ u 8=s 8+1 ∧ u (s 8)=s (s 6) ∧
      u 10=s (s 6) ∧ ∀i,safe i→i≠s 8→u i=s i:=by
  let x:=write s 10 (s (s 6))
  let y:=write x (x 8) (x 10)
  let z:=write y 8 (y 8+1)
  let t:=write z 6 (z 6+1)
  have a:Paint (read 10 6) s x 1:=.act _ _
  have b:Paint (emitAt 8 10) x y 1:=.act _ _
  have c:Paint (inc 8) y z 1:=.act _ _
  have d:Paint (inc 6) z t 1:=.act _ _
  refine ⟨t,a.join (b.join (c.join d)),?_,?_,?_,?_,?_⟩ <;>
    simp [t,x,y,z,write,safe] <;> grind

theorem spillAt (lo:22<s 8) (gap:s 8<s 6) (hi:s 6+xs.length=s 7) (r:row s (s 6) name xs):
    ∃u,Paint spill s u (6*xs.length+1) ∧ u 8=s 8+xs.length ∧
      row u (s 8) name xs ∧ u 10=(xs.getLast?.map name).getD (s 10) ∧
      ∀j,safe j→(j<s 8∨s 8+xs.length≤j)→u j=s j:=by
  induction xs generalizing s with
  | nil=>
    exact ⟨s,⟨_,.done (by simpa using Nat.le_of_eq hi.symm),by decide⟩,rfl,by intro _ _ h;simp at h,rfl,fun _ _ _=>rfl⟩
  | cons i xs ih=>
    rw [List.length_cons] at hi
    obtain ⟨t,ev,a,b,c,d,same⟩:=pourAt lo gap
    have e:=same 7 (by unfold safe;decide) (by omega)
    have tail:row t (t 6) name xs:=by
      intro j y h
      rw [a,show s 6+1+j=s 6+(j+1) by omega,same _ (by unfold safe;omega) (by omega)]
      exact r (j+1) y (by simpa using h)
    obtain ⟨u,g,h₁,h₂,tg,keep⟩:=ih (by omega) (by omega) (by omega) tail
    have atHead:s (s 6)=name i:=r 0 i rfl
    rw [List.length_cons]
    refine ⟨u,(Paint.more (i:=6) (j:=7) (by omega) ev g).le (by omega),by omega,?_,?_,?_⟩
    · intro j x hit
      cases j with
      | zero=>
        have v:i=x:=by simpa using hit
        rw [Nat.add_zero,keep _ (by unfold safe;omega) (.inl (by omega)),c,atHead,v]
      | succ j=>
        rw [show s 8+j.succ=t 8+j by omega]
        exact h₂ j x (by simpa using hit)
    · rw [tg,d,atHead]
      cases xs with
      | nil=>rfl
      | cons a ys=>simp [List.getLast?_eq_some_getLast (show a::ys≠[] by simp)]
    intro j ok off
    rw [keep _ ok (by omega),same _ ok (by omega)]

theorem stockpile (a:row s (s 6) name xs) (low:22<s 8) (gap:s 8<s 6)
    (endAt:s 6+xs.length=s 7) (pin:s 21=s 8) (last:s 8+k=s 22)
    (fit:xs.length≤k):
    ∃t,Paint stock s t (cost xs.length k) ∧ seeded t (s 13) (s 8) name xs k ∧
      ∀j,safe j→(j<s 8∨s 22≤j)→t j=s j:=by
  let z:=write s 10 0
  have run:Paint (clear 10) s z 1:=.act _ _
  have read (j:Nat) (h:j≠10):z j=s j:=by simp [z,write,h]
  have q:row z (z 6) name xs:=by
    intro j i hit
    rw [read 6 (by decide),read _ (by omega)]
    exact a j i hit
  obtain ⟨u,ev,r,l,t,frame⟩:=spillAt (by rw [read _ (by decide)];omega)
    (by rw [read _ (by decide),read _ (by decide)];omega)
    (by rw [read _ (by decide),read _ (by decide),endAt]) q
  rw [read 8 (by decide)] at r l frame
  rw [show z 10=0 by simp [z,write]] at t
  obtain ⟨v,g,out,same⟩:=finish low pin last fit r l t
    (fun j ok off=>(frame j ok off).trans (read _ ok.2.2.2.1))
  exact ⟨v,(run.join (ev.join g)).le (by unfold cost;omega),out,same⟩

#print axioms stockpile
end WordAudit.Clock.Gather
