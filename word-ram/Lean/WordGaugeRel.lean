import PortChartRegistry
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}

def PackedAt (sc : Scalars P) (u: Input F P) (B : List Nat) (w : Books P) (k x:Nat) :=
  ∃ f : Nat → Int,
    Wheel.Packed (coeff B) f ∧ (∀ i, ¬Ground u w k i → f i=0) ∧
    Enc sc (H w x - start w k) (code f (List.range (grand u)))

theorem lift (book : Docket w) (mk : k∈w.cs)
    (a : Bearings sc u B w k z) (child : Child w j k)
    (val : PackedAt sc u B w j x) : PackedAt sc u B w k x := by
  obtain ⟨f,hp,sil,fee⟩ := val
  obtain ⟨use,loc,charge⟩ := a.marked j child
  let p := a.chart.rule
  let side := z.wheel.side (2*j+1) true
  let q := fun i => side i + f i
  refine ⟨q,?_,?_,?_⟩
  · intro i
    change side i + f i=0 ∨ side i + f i=coeff B i ∨ side i + f i=coeff B i+coeff B i
    by_cases e : Ground u w j i
    · have hz : side i=0 := p.blanks _ use true i ((loc i).mpr e)
      rw [hz,Int.zero_add];exact hp i
    rw [sil _ e,Int.add_zero]
    by_cases h : side i=0
    · exact .inl h
    exact .inr (.inl (p.digits _ use true i h).2.2)
  · intro i off
    have no : ¬Ground u w j i := fun a=>off ⟨a.1,child.below _ a.2⟩
    have hz : side i = 0 := Classical.byContradiction
      (fun h=>off (p.digits _ use true i h).1)
    change side i+f i=0
    rw [hz,sil _ no,Int.zero_add]
  have eq : H w x-start w k = -w.p (bud w j)-w.p (tip w k)+(H w x-start w j) := by
    have e := book.fromTip mk
    change w.p (tip w k) - depths w (tip w k)=_ at e
    have f : start w j = -(w.p (bud w j)-ancestorPay w j) -
        (ancestorPay w j+ancestorPay w j) := rfl
    have d := book.childDepth mk child
    grind only
  rw [eq,ParityChain.code_add _ q side f (fun _ _=>rfl)]
  exact ParityPriceRead.add sc charge fee


theorem identified (a : Bearings sc u B w k z)
    (val : Identifies sc u B w k z x j b) : PackedAt sc u B w k x := by
  obtain ⟨f,t,p⟩ := val
  exact ⟨f, t.span a.chart, t.silent, p⟩

theorem atBase (v : Vault sc u g w) (mk : k∈w.cs) (even : u.m%2=0)
    (a : Bearings sc u g.B w k z) (idle : Quiet u g.B w k)
    (inax : x∈g.axes) (inside : w.sets k x=true)
    (out : ∀ j,Child w j k → w.sets j x ≠ true) :
    PackedAt sc u g.B w k x := by
  have d := Docket.vault v
  by_cases e : x=tip w k
  · refine ⟨fun _=>0,fun _=>.inl rfl,fun _ _=>rfl,?_⟩
    rw [e,d.fromTip mk,ParityChain.code_zero _ _ (fun _ _=>rfl)]
    unfold Enc
    rw [show start w k - start w k = 0 by grind only,Lean.Grind.IntModule.zero_zsmul]
    change (0:P)+0=0;grind only
  have raw : Heritage.Raw g w (fun _=>[]) k x :=
    ⟨inax,inside,e,fun i c h=>False.elim (out i c h)⟩
  obtain ⟨j,b,face⟩ := rawFace v mk raw
  rcases face with ⟨i,child,rfl,side⟩|⟨real,no,_⟩
  · rcases side with ⟨_,on⟩|⟨_,rfl⟩
    · exact False.elim (out i child on)
    obtain ⟨use,_,fee⟩ := a.marked _ child
    exact identified a (a.back d mk use fee (d.childDepth mk child))
  obtain ⟨_,_,t⟩ := a.directAt v mk even idle raw real no
  exact identified a t

/-- No local route hypothesis, no bound on the absolute dual, and no
depth multiplier. Descending through a marked child consumes only
coordinates outside its own ground support. -/
theorem packed (v : Vault sc u g w) (even : u.m%2=0)
    (bear : ∀ k∈w.cs,∃ z,Bearings sc u g.B w k z)
    (idle : ∀ k∈w.cs,Quiet u g.B w k)
    (mk : k∈w.cs) (inax : x∈g.axes) (inside : w.sets k x=true) :
    PackedAt sc u g.B w k x := by
  have aux (ls : List Nat)
      (ord : ls.Pairwise fun i j=>¬Below w.sets i j)
      (sub : ls⊆w.cs)
      (cl : ∀ i∈ls,∀ j,Child w j i→j∈ls) :
      ∀ i∈ls,w.sets i x=true → PackedAt sc u g.B w i x := by
    induction ls with
    | nil => intro i m;contradiction
    | cons a ls ih =>
      obtain ⟨left,ord⟩ := List.pairwise_cons.mp ord
      have cl' : ∀ i∈ls,∀ j,Child w j i→j∈ls := by
        intro i h j c
        exact (List.mem_cons.mp (cl i (List.mem_cons_of_mem _ h) j c)).resolve_left
          (fun e=>left i h (e ▸ c.below))
      have prev := ih ord (fun _ h=>sub (List.mem_cons_of_mem _ h)) cl'
      intro i h on
      rcases List.mem_cons.mp h with rfl|m
      · have ma := sub List.mem_cons_self
        obtain ⟨z,hz⟩ := bear _ ma
        by_cases yes : ∃j,Child w j i ∧ w.sets j x=true
        · obtain ⟨j,c,h⟩ := yes
          have m := (List.mem_cons.mp (cl i List.mem_cons_self j c)).resolve_left c.ne
          exact lift (Docket.vault v) ma hz c (prev _ m h)
        exact atBase v ma even hz (idle _ ma) inax on
          (fun j c h=>yes ⟨j,c,h⟩)
      exact prev _ m on
  exact aux w.cs (List.pairwise_reverse.mp v.top.order) (fun _ m=>m)
    (fun _ _ _ h=>h.key) k mk inside
#print axioms packed
end PortChart.Exit.Reopen.Gauge.Word
