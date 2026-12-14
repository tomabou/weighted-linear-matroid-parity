import BoardChronicleCompact
import BoardReleaseGuard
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

open Station (forgetKey)

theorem small (even : u.m%2=0) (a : Gauge.Plain u w k i) : i<grand u := by
  have lim:=Gauge.realBound even a.1.1
  omega

theorem Placement.free (p : Placement u w f label)
    (even : u.m%2=0) (top : Top w k) : label k∉below f := by
  intro m
  obtain ⟨x,a⟩:=hasParent.mp m
  obtain ⟨j,mj,rfl⟩:=(p.reach _).mp a.root
  rcases (p.stems _ mj _).mp a with plain|⟨i,c,e⟩
  · exact Nat.not_lt_of_ge (p.high k top.1) (small even plain)
  have eq:=p.inj _ c.key _ top.1 e
  subst i
  exact c.ne (top.2 j mj c.below).symm

theorem childDrop (nd : w.cs.Nodup) (top : Top w k) (mi:i∈w.cs.erase k) :
    Child (forgetKey w k) j i ↔ Child w j i := by
  obtain ⟨ne,old⟩:=nd.mem_erase_iff.mp mi
  constructor
  · intro h
    refine ⟨List.mem_of_mem_erase h.key,h.ne,h.below,?_⟩
    intro l ml lo hi
    have nk:l≠k := by
      intro e; subst l
      exact ne (top.2 i old hi)
    exact h.direct _ (nd.mem_erase_iff.mpr ⟨nk,ml⟩) lo hi
  intro h
  have nk:j≠k := by
    intro e;subst j
    exact ne (top.2 i old h.below)
  exact ⟨nd.mem_erase_iff.mpr ⟨nk,h.key⟩,h.ne,h.below,
    fun l ml=>h.direct l (List.mem_of_mem_erase ml)⟩

theorem namesDrop (nd : w.cs.Nodup) (top : Top w k) (mi:i∈w.cs.erase k) :
    Names u (forgetKey w k) label i a ↔ Names u w label i a := by
  simp only [Names,Gauge.Plain,childDrop nd top mi]
  rfl

theorem Placement.drop (p:Placement u w f label) (nd : w.cs.Nodup) (top : Top w k) :
    Placement u (forgetKey w k) (FamilyDrop f (label k)) label := by
  refine ⟨p.base,fun i m=>p.high i (List.mem_of_mem_erase m),fun i m j n=>
      p.inj i (List.mem_of_mem_erase m) j (List.mem_of_mem_erase n),?_,?_⟩
  · intro x
    rw [PortLedger.dropCuts,List.mem_filter,p.reach]
    constructor
    · rintro ⟨⟨i,m,rfl⟩,ne⟩
      have neq:label i≠label k := by simpa using ne
      exact ⟨i,nd.mem_erase_iff.mpr ⟨fun e=>neq (congrArg _ e),m⟩,rfl⟩
    rintro ⟨i,m,rfl⟩
    obtain ⟨ne,n⟩:=nd.mem_erase_iff.mp m
    exact ⟨⟨_,n,rfl⟩,by simpa using (fun e=>ne (p.inj i n k top.1 e) : label i≠label k)⟩
  intro i mi a
  obtain ⟨ne,n⟩:=nd.mem_erase_iff.mp mi
  rw [dirDrop,namesDrop nd top mi,p.stems _ n]
  exact and_iff_right (fun e=>ne (p.inj _ n _ top.1 e))


#print axioms Placement.drop
#print axioms Placement.free
end PortChart.Exit.Chronicle
