import BoardChronicleRoot
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

private theorem uniqueParent (f:Family) (nd:(below f).Nodup)
    (h:Dir f i a) (m:Dir f j a) : i=j := by
  obtain ⟨rw,rs,ne⟩:=List.nodup_append.mp nd
  have one (xs:List FiveRoundsLedger.Fork) (p:(xs.flatMap kids).Nodup)
      {x y:FiveRoundsLedger.Fork} (mx:x∈xs) (my:y∈xs) (ax:a∈kids x) (ay:a∈kids y) : x=y := by
    induction xs with
    | nil => contradiction
    | cons z xs ih =>
      obtain ⟨_,q,d⟩:=List.nodup_append.mp (List.flatMap_cons ▸ p)
      rcases List.mem_cons.mp mx with rfl|u <;> rcases List.mem_cons.mp my with rfl|v
      · rfl
      · exact False.elim (d _ ax _ (List.mem_flatMap.mpr ⟨_,v,ay⟩) rfl)
      · exact False.elim (d _ ay _ (List.mem_flatMap.mpr ⟨_,u,ax⟩) rfl)
      exact ih q u v
  rcases h with hi|⟨x,mx,rfl,ax⟩ <;> rcases m with hj|⟨y,my,rfl,ay⟩
  · have same (xs : List (Nat×Nat)) (p:(xs.map Prod.snd).Nodup) (m:(i,a)∈xs) (n:(j,a)∈xs) : i=j := by
      induction xs with
      | nil => contradiction
      | cons z xs ih =>
        obtain ⟨ne,q⟩:=List.nodup_cons.mp (List.map_cons ▸ p)
        rcases List.mem_cons.mp m with u|u <;> rcases List.mem_cons.mp n with v|v
        · exact congrArg Prod.fst (u.trans v.symm)
        · subst z;exact False.elim (ne (List.mem_map.mpr ⟨_,v,rfl⟩))
        · subst z;exact False.elim (ne (List.mem_map.mpr ⟨_,u,rfl⟩))
        exact ih q u v
    exact same _ rw hi hj
  · exact False.elim (ne _ (List.mem_map.mpr ⟨_,hi,rfl⟩) _ (List.mem_flatMap.mpr ⟨_,my,ay⟩) rfl)
  · exact False.elim (ne _ (List.mem_map.mpr ⟨_,hj,rfl⟩) _ (List.mem_flatMap.mpr ⟨_,mx,ax⟩) rfl)
  exact congrArg _ (one _ rs mx my ax ay)

theorem charged (v:Forest g f) (h:Dir f k i) : i∉below (FamilyDrop f k) := by
  intro m
  obtain ⟨j,a⟩:=hasParent.mp m
  obtain ⟨ne,r⟩:=dirDrop.mp a
  exact ne (uniqueParent _ v.once r h)

theorem credit (p:Placement u w f label) (v:Forest g f) (m:k∈w.cs)
    (nd:L.Nodup) (each:∀i∈L,Names u w label k i) :
    (below (FamilyDrop f (label k))).length+L.length≤(below f).length := by
  have arcs : ∀i∈L,Dir f (label k) i := fun i z=>(p.stems k m i).mpr (each i z)
  have sub : L⊆below f:=fun i z=>hasParent.mpr ⟨_,arcs i z⟩
  have bound : PortLedger.UniqueIn (below (FamilyDrop f (label k))++L) (below f) := by
    refine ⟨List.nodup_append.mpr ⟨PortLedger.dropBelowSub.nodup v.once,nd,?_⟩,
      List.append_subset.mpr ⟨PortLedger.dropBelow,sub⟩⟩
    intro x hx y hy e
    exact charged v (arcs y hy) (e ▸ hx)
  simpa only [List.length_append] using PortLedger.placed bound

theorem maximum (v:Forest g f) : (below f).length ≤ 3*g := by
  have h:=PortLedger.placed ⟨v.once,v.owned⟩
  have t:=PortLedger.forest_bound v
  have l:=v.leaves
  simp only [nodes,cuts,List.length_append,List.length_map] at h t
  omega

#print axioms credit
#print axioms maximum
end PortChart.Exit.Chronicle
