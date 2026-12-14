import PortChartAmbientAt
import ParityInvariantTriangle

namespace PortChart.Exit.Page
open Lean.Grind ParityCode ParityBridge ParityBud ParityConnectWitness ParityConnectPivot
  ParityInvariantTriangle ForestLine.Executable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {F Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {G : ParityBR.Graph Nat} {V₀ V₁ X Y : List Nat} {J : Nat}
  (z : Proposal F Q)

def r := (z.R++z.U)++z.C
def c := (z.Z++z.W)++z.T
def pivot := r z ++ c z
def deleted := z.U++z.W
def dummy := (z.D++z.E)++deleted z
def live := (z.B++(z.D++z.U))++(z.N++(z.E++z.W))

structure Before {z : Proposal F Q} (ann : Annotated z G) (J : Nat) (V₀ V₁ : List Nat) : Prop where
  mem : J ∈ ann.d.cs
  positive : 0 < ann.d.q J
  preRows : V₀ ⊆ z.B++(z.D++z.U)
  preCols : V₁ ⊆ z.N++(z.E++z.W)
  inside : ∀ i ∈ V₀++V₁, ann.d.S J i = true
  distinct : (V₀++V₁).Nodup
  padded : ParityConnectPad.Padded ann.d (V₀++V₁)
  included : ∀ i ∈ dummy z, ann.d.S J i = true → i ∈ V₀++V₁

def Moved {z : Proposal F Q} (ann : Annotated z G) (J : Nat) (V₀ V₁ X Y : List Nat) :=
  ∀ i, i ∈ X++Y ↔ ann.d.S J i = true ∧
    ((i ∈ V₀++V₁ ∧ i ∉ pivot z) ∨ (i ∈ pivot z ∧ i ∉ V₀++V₁))

variable {z} (ann : Annotated z G)
include ann in
theorem contained (i : Nat) (mem : i ∈ live z ∨ i ∈ pivot z) :
    i ∈ z.rows ∨ i ∈ z.cols ∨ i ∈ deleted z := by
  have h := ann.plan.labels.live.mem_iff (a:=i)
  have l := ann.plan.labels.old.mem_iff (a:=i)
  have g : i ∈ z.Z → i ∈ z.N := fun hz => ann.plan.labels.inside hz
  simp only [live,pivot,r,c,Proposal.rows,Proposal.cols,deleted,List.mem_append] at h l mem ⊢
  grind only

theorem touched (z : Proposal F Q) (i : Nat) (mem : i ∈ deleted z) : i ∈ pivot z := by
  simp only [pivot,r,c,deleted,List.mem_append] at mem ⊢
  grind only

include ann in
theorem retained (i : Nat) (mem : i ∈ z.D++z.E) : i ∉ pivot z := by
  have nd := ann.layoutAll
  have l := ann.plan.labels.old.mem_iff (a:=i)
  have g : i ∈ z.Z → i ∈ z.N := fun hz => ann.plan.labels.inside hz
  simp only [List.nodup_append,List.mem_append,pivot,r,c] at nd mem l ⊢
  grind

include ann in
theorem reserved (i : Nat) (mem : i ∈ z.C ++ z.T) : i ∈ pivot z ∧ i ∉ live z := by
  have nd := (List.nodup_append.mp ann.layoutAll).2.2
  have off := fun a => nd i a i mem rfl
  simp only [live,pivot,r,c,List.mem_append] at mem off ⊢
  grind only

variable {ann} (a : Before ann J V₀ V₁) (m : Moved ann J V₀ V₁ X Y)

include a in
theorem liveOld (i : Nat) (mem : i ∈ V₀++V₁) : i ∈ live z :=
  List.mem_append.mpr ((List.mem_append.mp mem).imp (fun t => a.preRows t)
    (fun t => a.preCols t))

include a m in
theorem remains (i : Nat) (mem : i ∈ X++Y) :
    (i ∈ z.rows ∨ i ∈ z.cols) ∧ i ∉ deleted z := by
  obtain ⟨hit,e⟩ := (m i).mp mem
  have off : i ∉ deleted z := fun d => by
    have old := a.included _ (List.mem_append_right _ d) hit
    have used := touched z _ d
    grind only
  have on := contained ann i (e.imp (fun x => liveOld a _ x.1) (fun x => x.1))
  exact ⟨on.imp_right (fun t => t.resolve_right off),off⟩

include a m in
theorem dummies (i : Nat) (mem : i ∈ z.D++z.E ∨ i ∈ z.C ++ z.T) (hit : ann.d.S J i = true) :
    i ∈ X++Y := by
  apply (m i).mpr
  refine ⟨hit,?_⟩
  rcases mem with old|fresh
  · exact .inl ⟨a.included _ (List.mem_append_left _ old) hit,retained ann _ old⟩
  have ⟨used,out⟩ := reserved ann i fresh
  exact .inr ⟨used,fun v => out (liveOld a _ v)⟩

theorem gate (ann : Annotated z G) {p : ParityPeelPass.Gate Nat} (hp : p ∈ z.gates) :
    (p.row ∈ z.D++z.E ∨ p.row ∈ z.C ++ z.T) ∧
    (p.col ∈ z.D++z.E ∨ p.col ∈ z.C ++ z.T) := by
  rcases List.mem_append.mp hp with old|fresh
  · rw [←ann.labels.rows,←ann.labels.cols]
    exact ⟨.inl (List.mem_append_left _ (List.mem_map_of_mem old)),
      .inl (List.mem_append_right _ (List.mem_map_of_mem old))⟩
  exact ⟨.inr (List.mem_append_right _ (List.mem_map_of_mem fresh)),
    .inr (List.mem_append_left _ (List.mem_map_of_mem fresh))⟩

include a in
theorem generate :
    ∃ X Y, Moved ann J V₀ V₁ X Y ∧ ∃ I F₀ R₀ C₀ Alt,
      Request ann.d z.B' z.N' z.R z.Z z.oldGates z.newGates
        J I F₀ R₀ C₀ V₀ V₁ Alt X Y := by
  obtain ⟨I,R₀,l,si⟩ := ParityInvariantTriangle.split (ann.d.S J) (r z)
  obtain ⟨F₀,C₀,t,sj⟩ := ParityInvariantTriangle.split (ann.d.S J) (c z)
  have p := ann.plan.labels
  have first : Exchange ((z.B++(z.D++z.U))++z.C) ((z.rows)++z.W) (r z) (c z) :=
    ⟨⟨_,ParityPeel.split_before p,ParityPeel.split_after p⟩,ParityPeel.outside p⟩
  have sub : V₀ ⊆ (z.B++(z.D++z.U))++z.C :=
    fun _ h => List.mem_append_left _ (a.preRows h)
  obtain ⟨Alt,X,Y,initial,last,x,y,move⟩ := triangle first p.before p.after l t si sj
    a.distinct sub (fun _ h => p.sep _ (a.preCols h)) a.inside
  have m : Moved ann J V₀ V₁ X Y := move
  have row : X ⊆ z.rows := by
    intro i hi
    have e := (remains a m i (List.mem_append_left _ hi)).2
    exact (List.mem_append.mp (x hi)).resolve_right (fun h => e (List.mem_append_right _ h))
  have col : Y ⊆ z.cols := by
    intro i hi
    have e := (remains a m i (List.mem_append_right _ hi)).1
    exact e.resolve_left (fun h => y i hi (List.mem_append_left _ h))
  refine ⟨X,Y,m,I,F₀,R₀,C₀,Alt,a.mem,a.positive,l,t,si,sj,a.preRows,a.preCols,
    fun _ h => a.inside _ (List.mem_append_left _ h),
    fun _ h => a.inside _ (List.mem_append_right _ h),
    a.distinct,a.padded,initial,last,row,col,fun k h => ((m k).mp h).1,?_,?_⟩
  · intro p hp hit
    have mem := dummies a m _ (gate ann hp).1 hit
    exact (List.mem_append.mp mem).resolve_right
      (fun e => ann.plan.post _ (col e) (List.mem_append_left _ (ann.place hp).1))
  · intro p hp hit
    have mem := dummies a m _ (gate ann hp).2 hit
    exact (List.mem_append.mp mem).resolve_left
      (fun e => ann.plan.post _ (ann.place hp).2 (List.mem_append_left _ (row e)))


#print axioms contained
#print axioms touched
#print axioms retained
#print axioms reserved
#print axioms liveOld
#print axioms remains
#print axioms dummies
#print axioms gate
#print axioms generate
end PortChart.Exit.Page
