import ForestMeter

/-! The entire second fold up to the new physical array scan. The
proof operates on the result of the executable decision function. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParityGuard ParitySenderTrack
  ParityBud ParityCollision ParityFrontier ParityFrontierRound
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P}

namespace Executive.Packet
variable (k : Packet u sc)

theorem measured :
    k.raw.before u = budget k.p (ends (lines u)) := by
  have waits : unreached (ends (lines u)) ((select u k.raw.z).blockAt u)
      k.raw.b.state.R = waiting k.p (ends (lines u)) := by
    apply List.filter_congr
    intro i _
    have test : (k.raw.b.state.R.any fun z => decide (k.p.g.block z = k.p.g.block i)) =
        reached k.p i := by
      apply Bool.eq_iff_iff.mpr
      change _ ↔ (k.raw.b.state.R.any fun z =>
        decide (k.p.g.role z = .plus ∧ k.p.g.block z = k.p.g.block i)) = true
      simp only [List.any_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨z,m,e⟩ => ⟨z,m,(k.landed.send _).mpr m,e⟩,
        fun ⟨z,m,_,e⟩ => ⟨z,m,e⟩⟩
    exact congrArg Bool.not test
  rw [Ticket.before,fuel,budget,k.ordered,waits]
  rfl

theorem rescanned (same : k.raw.together u = true) : k.raw.rescan u = none := by
  rw [Ticket.rescan,List.find?_eq_none]
  rintro ⟨i,j⟩ m hit
  obtain ⟨x,hx,hit'⟩ := List.mem_flatMap.mp m
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit'
  cases eq
  obtain ⟨apart,e,touch⟩ := _root_.of_decide_eq_true hit
  exact k.noStrong same hx hy apart e touch

theorem drop (same : k.raw.together u = true) :
    k.raw.after u < k.raw.before u ∧ k.raw.before u < 8 * (lines u).length + 2 := by
  refine ⟨?_,by rw [k.measured]; exact ParityFrontierRound.bounded u k.p⟩
  rw [Ticket.after,k.rescanned same]
  exact fuelDrop (ParityPad.nd u) (fun _ _ e => (k.raw.branches u).respect e) (k.raw.retained u)

#print axioms measured
#print axioms rescanned
#print axioms drop

end Executive.Packet

namespace Executable
variable {e : Ticket F P}

structure Forked (u : Input F P) (e : Ticket F P) : Prop where
  keys : (e.groups u).Nodup
  count : 0 < (e.groups u).length
  real : (e.again u).Represents u
  axes : (e.again u).Sparse
  basis : (e.again u).B = e.t.B
  rest : (e.again u).N = e.t.N
  rows : (e.again u).D.length = (e.shelf u).D.length + (e.splice u).stem.toList.length
  cols : (e.again u).E.length = (e.shelf u).E.length + (e.splice u).stem.toList.length
  erase : ∀ r, (e.splice u).stem = some r → ∀ i ∈ (e.shelf u).axes,
    (select u e.z).blockAt u i ∈ e.groups u → ¬Touch (e.again u).M r i
  scanned : e.rescan u = none
  strict : e.after u < e.before u
  bound : e.before u < 8 * (lines u).length + 2

theorem forked (even : u.m%2 = 0) (cert : Certified u sc e) (same : e.together u = true) :
    Forked u e := by
  let k := Executive.Packet.build even cert
  obtain ⟨nd,pos,_⟩ := k.grouped same
  obtain ⟨rep,sparse,b,n,_⟩ := k.rebuilt
  have sizes := (e.shelf u).sizes (e.splice u)
  exact ⟨nd,pos,rep,sparse,b,n,sizes.1,sizes.2,fun r h i m inc =>
    k.noParentContact same h (by change i ∈ (k.raw.shelf u).axes at m; rw [k.shelfRead] at m; exact m)
      inc,k.rescanned same,(k.drop same).1,(k.drop same).2⟩

theorem contracted (h : decideNext u sc = .fold e) : Forked u e := by
  have eq := decision u sc
  rw [h] at eq
  exact forked (mergeEven eq.1) eq.2.1 eq.2.2

#print axioms forked
#print axioms contracted

end Executable
end ForestLine
