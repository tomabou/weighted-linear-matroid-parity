import WordGrowRosterLoop
namespace WordAudit.Foreign.Weave.Roster
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {s t u:Slots} {d a r j n x z e m k q:Nat} {xs ys:List Nat}

def insert (i:Nat):Plot:=copy 23 i ⋈ₛ accept 24
def phase (e r i:Nat):Plot := gather e r ⋈ₛ insert i

theorem insertRun (dst:s 22=d) (lo:26<d) (key:s 24=z) (val:s j=x):
    ∃t,Paint (insert j) s t 7 ∧ Wrote s t d (choose z x) ∧ t 21=s 21 ∧
      t 22=d+(choose z x).length:=by
  let v:=write s 23 x
  have put:Paint (copy 23 j) s v 1:=by unfold v;rw [←val];exact .act _ _
  obtain ⟨t,paint,wr,p,q⟩:=acceptRun (r:=24) (s:=v) (x:=x) rfl (d:=d) dst lo key
  refine ⟨_,put.join paint,⟨wr.now,?_⟩,p,q⟩
  intro i h e
  rw [wr.frame i h e]
  unfold safe at h
  simp [v,write,show i≠23 by omega]

theorem filterKeep (out:z∉xs):xs.filter (· != z)=xs:=by
  refine List.filter_eq_self.mpr ?_
  intro i h
  have no:i≠z:=fun e=>out (e▸h)
  simp [no]

theorem mergePhase (src:s 21=a) (dst:s 22=d) (input:Fetch s a xs)
    (lo:26<d) (ls:26<a) (apart:a+xs.length≤d)
    (stop:s e=a+xs.length) (he:safe e) (ue:e≤26)
    (key:s 24=z) (valid:z∉xs)
    (val:s j=x) (hj:safe j) (uj:j≤26):
    ∃t,Paint (phase e 24 j) s t (10*xs.length+8) ∧ Wrote s t d (xs++choose z x) ∧
      t 21=a+xs.length ∧ t 22=d+(xs++choose z x).length:=by
  obtain ⟨v,run,wr,p,q⟩:=gatherRun src dst input lo ls (.inr apart) stop he ue key
    (by unfold safe;decide) (by decide)
  rw [filterKeep valid] at wr q
  obtain ⟨u,m,w,l,r⟩:=insertRun q (by omega)
    ((wr.reg lo (by unfold safe;decide) (by decide)).trans key)
    ((wr.reg lo hj uj).trans val)
  refine ⟨u,(run.join m).le (by omega),wr.merge w lo,l.trans p,?_⟩
  rw [r,List.length_append];omega

theorem filterLen (xs:List Nat) (z:Nat):(xs.filter (· != z)).length≤xs.length:=
  List.length_filter_le ..

theorem chooseMem (v:x≠z ∨ x=z):z∉choose z x:=by
  rcases v with e|e <;> simp [choose,e,Ne.symm]

theorem filterNo (h:z∉xs) (x:Nat):z∉xs.filter (· != x):=
  fun l=>h (List.mem_filter.mp l).1

theorem composeNo {B D N E:List Nat} {t₁ t₂ w₁ w₂:Nat}
    (no:z∉B++D++N++E):z∉compose B D N E z t₁ t₂ w₁ w₂:=by
  simp only [List.mem_append,not_or] at no
  have l:z∉choose z w₁:=chooseMem (by omega)
  have r:z∉choose z w₂:=chooseMem (by omega)
  simp only [compose,List.mem_append,not_or]
  exact ⟨⟨⟨⟨⟨no.1.1.1,l⟩,filterNo no.1.1.2 _⟩,no.1.2⟩,r⟩,filterNo no.2 _⟩

theorem composeLen (B D N E:List Nat) (z t₁ t₂ w₁ w₂:Nat):
    (compose B D N E z t₁ t₂ w₁ w₂).length≤(B++D++N++E).length+2:=by
  have a:=filterLen D t₁;have b:=filterLen E t₂
  have c:=chooseLen z w₁;have d:=chooseLen z w₂
  simp only [compose,List.length_append];omega

#print axioms mergePhase
end WordAudit.Foreign.Weave.Roster
