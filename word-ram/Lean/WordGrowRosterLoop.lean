import WordGrowRosterPick
namespace WordAudit.Foreign.Weave.Roster
set_option maxHeartbeats 500000
set_option maxRecDepth 5800
variable {s t u:Slots} {d a r j n x z e m:Nat} {xs ys:List Nat}

def part (r:Nat):Plot:=read 23 21 ⋈ₛ accept r ⋈ₛ inc 21
def gather (e r:Nat):Plot:=.loop 21 e (part r)

theorem chooseLen (z x:Nat):(choose z x).length≤1:=by unfold choose;split<;>simp

theorem pickEq (z x:Nat) (xs:List Nat):
    (x::xs).filter (· != z)=choose z x++xs.filter (· != z):=by
  by_cases eq:x=z <;> simp [choose,eq]

theorem singleton (src:s 21=a) (dst:s 22=d) (lo:26<d) (key:s r=z)
    (first:s a=x) (hr:safe r) :
    ∃t,Paint (part r) s t 8 ∧ Wrote s t d (choose z x) ∧ t 21=a+1 ∧
      t 22=d+(choose z x).length:=by
  let v:=write s 23 x
  have load₀:Paint (read 23 21) s v 1:=by unfold v;rw [←first,←src];exact .act _ _
  have keep (i:Nat) (g:safe i): v i=s i:=by unfold safe at g;simp [v,write,show i≠23 by omega]
  obtain ⟨t,p,wr,fst,snd⟩:=acceptRun (s:=v) (x:=x) rfl (d:=d) dst lo ((keep _ hr).trans key)
  have value:t 21=a:=fst.trans src
  let w:=write t 21 (a+1)
  have more:Paint (inc 21) t w 1:=by unfold w;rw [←value];exact .act _ _
  have stay (i:Nat) (g:safe i):w i=t i:=by unfold safe at g;simp [w,write,show i≠21 by omega]
  refine ⟨w,load₀.join (p.join more),⟨?_,?_⟩,rfl,snd⟩
  · intro j x g
    rw [stay _ (.inr (by omega))]
    exact wr.now _ _ g
  intro i g h
  rw [stay _ g,wr.frame _ g h,keep _ g]

theorem gatherRun (src:s 21=a) (dst:s 22=d) (input:Fetch s a xs)
    (lo:26<d) (ls:26<a) (apart:d+xs.length≤a ∨ a+xs.length≤d)
    (stop:s e=a+xs.length) (he:safe e) (ue:e≤26)
    (key:s r=z) (hr:safe r) (ur:r≤26):
    ∃t,Paint (gather e r) s t (10*xs.length+1) ∧ Wrote s t d (xs.filter (· != z)) ∧
      t 21=a+xs.length ∧ t 22=d+(xs.filter (· != z)).length:=by
  induction xs generalizing s a d with
  | nil=>exact ⟨s,⟨1,.done (by simp only [stop,src,List.length_nil, Nat.add_zero];omega),
      by decide⟩,Wrote.empty _ _,src,dst⟩
  | cons x xs ih=>
    obtain ⟨t,run,wr,fst,snd⟩:=singleton src dst lo key input.first hr
    have len:=chooseLen z x
    simp only [List.length_cons] at apart stop
    have next:Fetch t (a+1) xs:=wr.transport input.drop (by omega) (by omega)
    obtain ⟨u,m,wr₁,c,u₁⟩:=ih fst snd next (by omega) (by omega) (by omega)
      (by rw [wr.reg lo he ue,stop];omega) ((wr.reg lo hr ur).trans key)
    have q:s 21<s e:=by rw [src,stop];omega
    refine ⟨u,(Paint.more q run m).le (by rw [List.length_cons];omega),?_,?_,?_⟩
    · rw [pickEq]
      exact wr.merge wr₁ lo
    · rw [List.length_cons];omega
    rw [pickEq,List.length_append,u₁];omega

#print axioms gatherRun
end WordAudit.Foreign.Weave.Roster
