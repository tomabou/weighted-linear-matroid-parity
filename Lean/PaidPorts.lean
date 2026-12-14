import ParityImmRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The normal cut may now have positive price. Its trace on each
outgoing route is the entire triple, while it omits the incoming bud. -/
namespace PaidPorts
open ParityBR ParityBRChain ParityBRUnique ParitySenderPair ParitySenderCuts ParityBud

variable {G : Graph Nat} {t d g a : Nat}

theorem triple (nd : [t,g,a].Nodup) (tg : G.edge t g) (gt : G.edge g t)
    (off : ∀ c, G.pos c → (∀ i ∈ [t,g,a], ¬ c i) ∨ (∀ i ∈ [t,g,a], c i)) :
    Port G [t,g,a] [t,g,a] a := by
  refine ⟨nd,by simp,?_,fun _ _ _ _ _ _ hj _ => hj,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    apply retype _ (ParityConnectPad.pair tg gt nd.1.1)
    intro i
    simp [holes]
    grind
  · intro c hc ca
    have all := (off c hc).resolve_left (fun h => h a (by simp) ca)
    exact ⟨[t,g,a],nd,by simp,fun i => ⟨fun hi => ⟨hi,all i hi⟩,And.left⟩⟩

theorem certify (nd : [d,t,g,a].Nodup) (tg : G.edge t g) (gt : G.edge g t)
    (ta : G.edge t a) (atip : G.edge a t)
    (off : ∀ c, G.pos c → (∀ i ∈ [t,g,a], ¬ c i) ∨ ((∀ i ∈ [t,g,a], c i) ∧ ¬ c d)) :
    ImmPath.Paths G t d g a := by
  have n := (List.nodup_cons.mp nd).2
  have perm : [t,a,g].Perm [t,g,a] := (List.Perm.swap _ _ _).cons _
  have p := triple n tg gt (fun c hc => (off c hc).imp_right And.left)
  have q := triple (perm.nodup_iff.mpr n) ta atip (by
    intro c hc
    rcases off c hc with empty|⟨full,_⟩
    · exact .inl (fun i hi => empty i (perm.mem_iff.mp hi))
    · exact .inr (fun i hi => full i (perm.mem_iff.mp hi)))
  have big : Port G [d,t,g,a] [t,g,a] a := by
    refine ⟨n,by simp,p.child.unique,?_,p.child.odd⟩
    intro c hc i hi ci j hj cj
    have far := ((off c hc).resolve_left (fun h => h i hi ci)).2
    exact (List.mem_cons.mp hj).resolve_left (fun eq => far (eq ▸ cj))
  have b := ParitySenderPair.block big (fun _ m => List.mem_cons_of_mem _ m) (by simp)
  have bud := singleton G [d,t,g,a] d (fun _ => True) List.mem_cons_self (by
    intro c hc cd j hj cj
    have empty := (off c hc).resolve_right (fun h => h.2 cd)
    exact (List.mem_cons.mp hj).resolve_right (fun mem => empty j mem cj))
  refine ⟨nd,p,q,⟨⟨by simp,rfl,bud.br4,bud.isolated,bud.odd⟩,
    .inl (fun _ _ l r => (List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)⟩,
    b.br5,?_,?_,b⟩
  · intro s hs
    rcases off _ hs with empty|⟨full,_⟩
    · have z := (ParityTight.zero s (xs:=[t,g,a])).mpr empty
      have z' := (ParityTight.zero s (xs:=[t,a,g])).mpr
        (fun i hi => empty i (perm.mem_iff.mp hi))
      exact ⟨fun k => (k z).elim,fun k => (k z').elim⟩
    · have ft : s t = true := full t (by simp)
      have fg : s g = true := full g (by simp)
      have fa : s a = true := full a (by simp)
      simp [Odd,pop,ft,fg,fa]
  · intro s
    simp only [Odd,pop]
    cases s d <;> decide

#print axioms triple
#print axioms certify
end PaidPorts
