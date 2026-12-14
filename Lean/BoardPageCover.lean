import BoardPageTrim
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false

open Reopen.Gauge (Settled exposed)
open Reopen.Gauge.Heritage (Child)
open Reopen (cabin cabin_iff)
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {r₁ r₂ z₁ z₂ : Nat} {n : Nat→Nat}
  (mj : j∈w.cs) (seen : (w.link j).1∈w.stalk k::L)
local notation "M" => (w.wires s.desk)
local notation "R" => (L.filter (w.sets j))
set_option maxHeartbeats 3600000

variable (pos : 0<w.q j) (mi : i∈L) (q : Match (w.wires s.desk) (holes L i) m)
  (both : Double s.desk.shelf w) (live : Settled sc u s.desk.shelf w routes j)


variable (even : u.m%2=0) (free : Free u s.desk s.mark)
  (occ : Occupies u w (w.stalk k::L)) (N : Match (w.wires s.desk) (holes L i) n)


theorem readZero (sc : Scalars P) (r : Nat) : reader sc r 0=[] := by
  have z (S : List Nat) : ParityRoute.code (digits [] []) S=0 := by
    induction S with
    | nil => rfl
    | cons a L ih => simp [ParityRoute.code,ih,digits]
  have eq := parsed sc [] [] r
  have empty (S : List Nat) : S.filter (fun _=>false)=[] := by
    induction S with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simpa [z,IntModule.zero_zsmul,empty] using eq

include p h mk occ
theorem occSub (cab : Cabinet s w) (mj : j∈w.cs) (seen : (w.link j).1∈Y) :
    Occupies u w (w.stalk j::L.filter (w.sets j)) := by
  intro x a
  have dom := (p.insideMem h mk cab mj seen).mp a
  rcases dom.2 with rfl|on
  · obtain ⟨y,my,real,inside⟩ := occ _ ((p.selected mj innerTip).mpr seen)
    exact ⟨y,(p.insideMem h mk cab mj seen).mpr
      ⟨my,.inr (inside j mj ((docket h cab).both mj).1)⟩,real,
      fun l ml on=>inside l ml (tipCovers h cab ml mj outer on)⟩
  obtain ⟨y,my,real,inside⟩ := occ _ dom.1
  exact ⟨y,(p.insideMem h mk cab mj seen).mpr ⟨my,.inr (inside j mj on)⟩,real,inside⟩

include d mi q even free
theorem notOwnTip : i≠tip w k := by
  intro eq
  have e := p.realPerm h mk d even free mi q
  obtain ⟨y,my,real,_⟩ := occ (w.stalk k) (by simp)
  have my' := e.mem_iff.mp (mem_reals.mpr ⟨real,my⟩)
  unfold readReal at my'
  dsimp only at my'
  have zero : (Reopen.Gauge.start w k-Reopen.Gauge.start w k + (Reopen.Gauge.start w k-Reopen.Gauge.start w k)).aux=(0:P) := by
    change ((Reopen.Gauge.start w k).aux-(Reopen.Gauge.start w k).aux)+((Reopen.Gauge.start w k).aux-(Reopen.Gauge.start w k).aux)=0
    grind
  rw [eq,d.fromTip mk,zero,readZero] at my'
  exact List.not_mem_nil (a:=y) my'

include N
theorem matchedKnown (known : HasPage u s w k i) (mx : holes L i x) : m x=n x := by
  have only := (extracted h mk d even free known).1.only
  have eq := p.readPerm h mk d even free mi q occ
  have same : holes (readWord sc u w k i) i=holes L i := by
    funext z
    simp only [holes,eq.mem_iff]
  rw [same] at only
  obtain ⟨_,_,one⟩ := only
  exact (one _ q x mx).trans (one _ N x mx).symm

#print axioms notOwnTip
#print axioms matchedKnown
end Slice
end PortChart.Exit
