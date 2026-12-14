import ParityInvariantTriangle

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Generate the two post masks of a waiting parent from one old
interior. In particular there is no supplied auxiliary baseline, assumed
post-exchange decomposition, or hypothesis of a regular post matrix. -/
namespace ParityInvariantRequest
open Lean.Grind ParityCode ParityBridge ParityBud ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariantPrice ParityInvariantCuts
  ParityPeelPass ParityConnectWitness ParityInvariant ParityInvariantPost
  ParityConnectPivot ParityInvariantTriangle

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' V₀ V₁ X Y : List Nat} {J : Nat}
  (z : Collision u B B' Q)

def r := (z.R++z.U)++C' z
def c := (z.Z++z.W)++T z
def pivot := r z ++ c z
def deleted := z.U++z.W
def dummy := (z.D++z.E)++deleted z
def live := (B++(z.D++z.U))++(z.N++(z.E++z.W))

structure Interior (z : Collision u B B' Q) (J : Nat) (V₀ V₁ : List Nat) : Prop where
  mem : J ∈ z.dual.cs
  positive : 0 < z.dual.q J
  preRows : V₀ ⊆ B++(z.D++z.U)
  preCols : V₁ ⊆ z.N++(z.E++z.W)
  inside : ∀ i ∈ V₀++V₁, z.dual.S J i = true
  distinct : (V₀++V₁).Nodup
  padded : ParityConnectPad.Padded z.dual (V₀++V₁)
  included : ∀ i ∈ dummy z, z.dual.S J i = true → i ∈ V₀++V₁

def Moved (z : Collision u B B' Q) (J : Nat) (V₀ V₁ X Y : List Nat) :=
  ∀ i, i ∈ X++Y ↔ z.dual.S J i = true ∧
    ((i ∈ V₀++V₁ ∧ i ∉ pivot z) ∨ (i ∈ pivot z ∧ i ∉ V₀++V₁))

theorem layout :
    ParityConnectLabels.Layout B z.N B' z.N' z.D z.E z.U z.W (C' z) (T z) z.H z.R z.Z := by
  have a := ParityCollision.hit z
  exact ParityConnect.relabel (ParitySenderCuts.board a.left a.right a.diff a.saved a.marks
    z.slots a.listed)

theorem contained (i : Nat) (mem : i ∈ live z ∨ i ∈ pivot z) :
    i ∈ rows z ∨ i ∈ cols z ∨ i ∈ deleted z := by
  have h := z.slots.labels.live.mem_iff (a:=i)
  have l := z.slots.labels.old.mem_iff (a:=i)
  have g : i ∈ z.Z → i ∈ z.N := fun hz => z.slots.labels.enter hz
  simp only [live,pivot,r,c,rows,cols,deleted,List.mem_append] at h l mem ⊢
  grind only

theorem touched (i : Nat) (mem : i ∈ deleted z) : i ∈ pivot z := by
  simp only [pivot,r,c,deleted,List.mem_append] at mem ⊢
  grind only

theorem retained (i : Nat) (mem : i ∈ z.D++z.E) : i ∉ pivot z := by
  have nd := (layout z).nd
  have l := z.slots.labels.old.mem_iff (a:=i)
  have g : i ∈ z.Z → i ∈ z.N := fun hz => z.slots.labels.enter hz
  simp only [List.nodup_append,List.mem_append,pivot,r,c] at nd mem l ⊢
  grind

theorem reserved (i : Nat) (mem : i ∈ C' z ++ T z) : i ∈ pivot z ∧ i ∉ live z := by
  have nd := (List.nodup_append.mp (layout z).nd).2.2
  have off := fun a => nd i a i mem rfl
  simp only [live,pivot,r,c,List.mem_append] at mem off ⊢
  grind only

variable {z} (a : Interior z J V₀ V₁) (m : Moved z J V₀ V₁ X Y)

include a in
theorem liveOld (i : Nat) (mem : i ∈ V₀++V₁) : i ∈ live z :=
  List.mem_append.mpr ((List.mem_append.mp mem).imp (fun t => a.preRows t)
    (fun t => a.preCols t))

include a m in
theorem remains (i : Nat) (mem : i ∈ X++Y) :
    (i ∈ rows z ∨ i ∈ cols z) ∧ i ∉ deleted z := by
  obtain ⟨hit,e⟩ := (m i).mp mem
  have off : i ∉ deleted z := fun d => by
    have old := a.included _ (List.mem_append_right _ d) hit
    have used := touched z _ d
    grind only
  have on := contained z i (e.imp (fun x => liveOld a _ x.1) (fun x => x.1))
  exact ⟨on.imp_right (fun t => t.resolve_right off),off⟩

include a m in
theorem dummies (i : Nat) (mem : i ∈ z.D++z.E ∨ i ∈ C' z ++ T z) (hit : z.dual.S J i = true) :
    i ∈ X++Y := by
  apply (m i).mpr
  refine ⟨hit,?_⟩
  rcases mem with old|fresh
  · exact .inl ⟨a.included _ (List.mem_append_left _ old) hit,retained z _ old⟩
  have ⟨used,out⟩ := reserved z i fresh
  exact .inr ⟨used,fun v => out (liveOld a _ v)⟩

theorem gate {p : Gate Nat} (hp : p ∈ gates z) :
    (p.row ∈ z.D++z.E ∨ p.row ∈ C' z ++ T z) ∧
    (p.col ∈ z.D++z.E ∨ p.col ∈ C' z ++ T z) := by
  rcases List.mem_append.mp hp with old|fresh
  · rw [←z.slots.rows,←z.slots.cols]
    exact ⟨.inl (List.mem_append_left _ (List.mem_map_of_mem old)),
      .inl (List.mem_append_right _ (List.mem_map_of_mem old))⟩
  exact ⟨.inr (List.mem_append_right _ (List.mem_map_of_mem fresh)),
    .inr (List.mem_append_left _ (List.mem_map_of_mem fresh))⟩

include a in
theorem generate :
    ∃ X Y, Moved z J V₀ V₁ X Y ∧ ∃ I F₀ R₀ C₀ Alt,
      Request z.dual B' z.N' z.R z.Z (z.old.map z.gate) (replacements z)
        J I F₀ R₀ C₀ V₀ V₁ Alt X Y := by
  obtain ⟨I,R₀,l,si⟩ := ParityInvariantTriangle.split (z.dual.S J) (r z)
  obtain ⟨F₀,C₀,t,sj⟩ := ParityInvariantTriangle.split (z.dual.S J) (c z)
  have p := ParityConnectLabels.labels (layout z)
  have first : Exchange ((B++(z.D++z.U))++C' z) ((rows z)++z.W) (r z) (c z) :=
    ⟨⟨_,ParityPeel.split_before p,ParityPeel.split_after p⟩,ParityPeel.outside p⟩
  have sub : V₀ ⊆ (B++(z.D++z.U))++C' z :=
    fun _ h => List.mem_append_left _ (a.preRows h)
  obtain ⟨Alt,X,Y,initial,last,x,y,move⟩ := triangle first p.before p.after l t si sj
    a.distinct sub (fun _ h => p.sep _ (a.preCols h)) a.inside
  have m : Moved z J V₀ V₁ X Y := move
  have row : X ⊆ rows z := by
    intro i hi
    have e := (remains a m i (List.mem_append_left _ hi)).2
    exact (List.mem_append.mp (x hi)).resolve_right (fun h => e (List.mem_append_right _ h))
  have col : Y ⊆ cols z := by
    intro i hi
    have e := (remains a m i (List.mem_append_right _ hi)).1
    exact e.resolve_left (fun h => y i hi (List.mem_append_left _ h))
  refine ⟨X,Y,m,I,F₀,R₀,C₀,Alt,a.mem,a.positive,l,t,si,sj,a.preRows,a.preCols,
    fun _ h => a.inside _ (List.mem_append_left _ h),
    fun _ h => a.inside _ (List.mem_append_right _ h),
    a.distinct,a.padded,initial,last,row,col,fun k h => ((m k).mp h).1,?_,?_⟩
  · intro p hp hit
    have mem := dummies a m _ (gate hp).1 hit
    exact (List.mem_append.mp mem).resolve_right
      (fun e => disjoint z (col e) (positioned z hp).1)
  · intro p hp hit
    have mem := dummies a m _ (gate hp).2 hit
    exact (List.mem_append.mp mem).resolve_left
      (fun e => disjoint z (positioned z hp).2 (row e))

#print axioms layout
#print axioms contained
#print axioms touched
#print axioms retained
#print axioms reserved
#print axioms liveOld
#print axioms remains
#print axioms dummies
#print axioms gate
#print axioms generate
end ParityInvariantRequest
