import PortChartRate

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityConnectSlots ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}


/-- Every field names a directly computed array of the proposal; in
particular there is no existential choice of pivot or of copied prices. -/
structure Capital (A : Nat→Nat→F) (rs : List Nat) (b : Proposal F Q) : Prop where
  basis : Basis A rs b.B'
  pivot : ∀ S,Product b.src b.target S (b.installed b.matching) b.pivot
  rep : Represents A rs b.B' b.N' b.dummyRows b.dummyCols b.table b.fit
  full : ∀ p∈b.gates, Full b.table p
  support : ParityInvariantPost.Panel b.table b.rows b.cols
  same : ∀ i∈b.beforeRows++b.beforeCols,b.copied i=b.a i
  df2 : ∀ i j,b.table i j≠0 → b.amount i j ≤ b.signed i+b.signed j
  df3 : ∀ k∈b.cs, b.signed (b.active k).row+b.signed (b.active k).col=b.p k

theorem Annotated.capital (h : Annotated b G)
    (out : ParityRound.Output h.d A rs b.M b.B b.N b.B' b.N' b.D b.E b.U b.W b.R b.Z
      b.oldGates b.newGates) : Capital A rs b := by
  obtain ⟨basis,m,_,o,_,_,I,q,up,pd,_,_,_,_,fin,full,⟨K,rep⟩⟩ := out
  have upd : h.up m q := up
  change ∀ S, Product b.src b.target S (b.installed m) I at pd
  have eq := h.table o pd
  have support : ParityInvariantPost.Panel b.table b.rows b.cols := by
    rw [eq]
    exact ParityInvariantPost.normalized _ (ParityInvariantPost.trimmed I b.rows b.cols)
  refine ⟨basis,?_,h.represent (K:=K) (by rw [eq];exact rep),?_,support,?_,?_,?_⟩
  · intro S i hi j hj
    rw [b.sameInstallation (h.same o) h.schedule]
    refine (pd S _ hi _ hj).trans ?_
    apply congr_lin
    intro k hk
    rw [h.computed o pd k hk j]
  · rw [eq];exact full
  · intro i mi
    exact (h.copy o upd i (.inl mi)).trans ((upd.1 i mi).trans (congrFun h.price i))
  · intro i j nz
    obtain ⟨ri,cj⟩ := support i j nz
    rw [h.readPrice o upd i (List.mem_append_left _ ri),
      h.readPrice o upd j (List.mem_append_right _ cj),h.signed q ri cj]
    have inequality := fin _ _ (show b.output I i j ≠0 from by rwa [←eq])
    rw [h.S,h.q,h.cs] at inequality
    exact inequality
  intro k mk
  have use := (h.indexed mk).1
  obtain ⟨ri,cj⟩ := h.place use
  rw [h.readPrice o upd _ (List.mem_append_left _ ri),
    h.readPrice o upd _ (List.mem_append_right _ cj),h.signed q ri cj,←h.fee mk]
  have equal := upd.2.2 _ use
  rw [h.S,h.q,h.cs] at equal
  exact equal.symm

#print axioms Annotated.capital
end PortChart.Exit
