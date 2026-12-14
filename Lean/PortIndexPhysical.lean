import PortIndexDescend

/-! Immutable shared cursor tree with disjoint stack area. Each node
contains the left pointer, endpoint record pointer, right pointer, block
cache. A live endpoint record contains the actual (one-based) block tag. -/
namespace PortIndexPhysical
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexDescend (Pushed left right hit move step loop)
open FiveScanIndex (Tree same depth)
open PortIndexPath (Frame Result down)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type}

inductive Resident (bound : Nat) (blockOf ix : Nat → Nat) : Tree Nat Nat → Nat → Prop where
  | nil : Resident bound blockOf ix .nil 0
  | node {m : Option Nat} {l r : Tree Nat Nat} {item a lp rp : Nat} :
    100≤a → a+3<bound →
    100≤item → item<bound → ix item=blockOf item+1 →
    ix a=lp → ix (a+1)=item → ix (a+2)=rp →
    ix (a+3)=PortIndexNode.word (.node m l item r) →
    Resident bound blockOf ix l lp → Resident bound blockOf ix r rp →
    Resident bound blockOf ix (.node m l item r) a

theorem Resident.room {n : Nat} {b ix : Nat → Nat} {t : Tree Nat Nat} {p : Nat}
    (h : Resident n b ix t p) : p=0 ∨ 100≤p := by
  cases h
  · exact Or.inl rfl
  · exact Or.inr ‹100≤_›

theorem Resident.transport {n : Nat} {b a c : Nat → Nat} {t : Tree Nat Nat} {p : Nat}
    (h : Resident n b a t p) (stable : ∀ i, 100≤i → i<n → c i=a i) :
    Resident n b c t p := by
  induction h with
  | nil => exact .nil
  | @node m l r item x lp rp xh xn ih inn tag la it rr mark vl vr il ir =>
    refine .node xh xn ih inn ?_ ?_ ?_ ?_ ?_ il ir
    · rwa [stable _ ih inn]
    · rwa [stable _ xh (by omega)]
    · rwa [stable _ (by omega) (by omega)]
    · rwa [stable _ (by omega) (by omega)]
    · rwa [stable _ (by omega) xn]

theorem Resident.child {n : Nat} {b : Nat → Nat} {x : Ctrl F P} {src : Nat}
    {t : Tree Nat Nat} (h : Resident n b x.index t (x.index src)) :
    PortIndexNode.HasChild x src t := by
  cases e : x.index src with
  | zero =>
    rw [e] at h
    cases h with
    | nil => exact ⟨by simp [e],Or.inl e,fun ne => False.elim (ne e)⟩
    | node h _ _ _ _ _ _ _ _ _ _ => omega
  | succ p =>
    rw [e] at h
    cases h with
    | @node m l r item _ lp rp a j k w tt aa bb cc dd ll rr =>
      exact ⟨by simp [e],Or.inr (e ▸ a),fun _ => by rw [e,dd]⟩

def stableBelow (n : Nat) (x y : Ctrl F P) : Prop :=
  ∀ i, 100≤i → i<n → y.index i=x.index i

structure Parsed (x y : Ctrl F P) (lp item rp k e : Nat) (l : Tree Nat Nat) : Prop where
  branch : y.index 92=(if same k l then if e=k then 1 else 2 else 0)
  left : y.index 61=lp
  item : y.index 62=item
  right : y.index 63=rp
  keep : ∀ i, i∉[61,62,63,88,89,90,92,94] → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

theorem inspect {n : Nat} {b : Nat → Nat} {l r : Tree Nat Nat} {m : Option Nat} {item k : Nat}
    (resident : Resident n b x.index (.node m l item r) (x.index 91))
    (zero : x.index 65=0) (forbid : x.index 64=k+1) :
    ∃ y, Runs sc u PortIndexLoad.classify x y 20 ∧
      Parsed x y (x.index (x.index 91)) item (x.index (x.index 91+2)) k (b item) l := by
  cases c : x.index 91 with
  | zero =>
    rw [c] at resident
    cases resident with
    | node bad _ _ _ _ _ _ _ _ _ _ => omega
  | succ p =>
    rw [c] at resident
    cases resident with
    | @node _ _ _ _ _ lp rp hi lim itemHi itemLim it q label right tag ll rr =>
      have cur : 100≤x.index 91 := by rwa [c]
      have eq : x.index (x.index 91+1)=item := by rwa [c]
      have kx : 100≤x.index (x.index 91+1) := by rwa [eq]
      let a := after sc x PortIndexLoad.load
      have h : PortIndexLoad.Record x a := PortIndexLoad.loaded cur kx
      have has : Resident n b a.index l (a.index 61) := by
        rw [h.lc,c,q]
        refine ll.transport (fun i lo _ => h.keep i (by omega) (by omega) (by omega) (by omega) (by omega))
      obtain ⟨y,run,out,u1,u2,u3,v,f,res,keep⟩ := PortIndexLoad.physical (sc:=sc) (u:=u)
        k (b item) l cur kx zero forbid (by rw [eq,it]) has.child
      exact ⟨y,run,⟨out,(by simpa [c] using u1),u2.trans eq,(by simpa [c] using u3),keep,v,f,res⟩⟩

#print axioms inspect
end PortIndexPhysical
