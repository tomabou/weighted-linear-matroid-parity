import WordRAMScan
import WordRadixTrace

/-! End-to-end correctness of a single four-sender comparison once the
packed table has been established. Store centered sender coordinates. -/
namespace WordPairMachine
open Lean.Grind ParityCode ParityPrice WordForest25 WordGram ForestLine.Executable

def pairTerms {X : Type} (x y u w : X) : WordGram.Terms X :=
  [(x,1),(y,1),(u,-1),(w,-1)]

theorem project_scan {C D : Type} (decode : C → Option D)
    (f : C → Int) (g : D → Int) (xs : List C)
    (exactValues : ∀ c, f c = ((decode c).map g).getD 0) :
    lexSign f xs = lexSign g (xs.filterMap decode) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases k : decode c with
    | none => simp [k,lexSign,exactValues c,ih]
    | some d => simp [k,lexSign,exactValues c,ih]

variable {P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {s : Book P}

noncomputable def centered (h : s.Catalogue sc) (names : Nat → s.Sender)
    (decode : WordRAM.Coord → Option Nat) : WordRAM.Store :=
  fun x c => ((decode c).map (fun i => 2 * h.tree.digit (names x) i)).getD 0

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem centered_bound (h : s.Catalogue sc) (names : Nat → s.Sender)
    (decode : WordRAM.Coord → Option Nat) (x : Nat) (c : WordRAM.Coord) :
    (centered h names decode x c).natAbs ≤ 4 := by
  unfold centered
  cases k : decode c with
  | none => simp
  | some i =>
    simp only [Option.map_some,Option.getD_some]
    have e := h.tree.bounded (names x) i
    omega

theorem compare_correct {b m r w : Nat} {mem : WordRAM.Mem b} {ρ : WordRAM.Env b}
    (h : s.Catalogue sc) (names : Nat → s.Sender) (decode : WordRAM.Coord → Option Nat)
    (ordered : (WordRAM.order r w).filterMap decode = s.ls.reverse)
    (x y u v : Nat)
    (call : WordRAM.Call ρ 4 r w) (pack : WordRAM.Packed mem m 1 (pairTerms x y u v))
    (tab : WordRAM.Table mem (centered h names decode) m r w)
    (room : WordRAM.Room b 4 1 4 w) :
    ∃ z p, WordRAM.Eval mem ρ WordRAM.compareGram z p ∧ WordRAM.Fits b z ∧
      p ≤ WordRAM.queryCost r w 4 ∧
      (s.g.h (names x).val + s.g.h (names y).val ≤ s.g.h (names u).val + s.g.h (names v).val ↔
       (s.g.h (names x).val + s.g.h (names y).val).main ≤
         (s.g.h (names u).val + s.g.h (names v).val).main ∧
       ((s.g.h (names u).val + s.g.h (names v).val).main ≤
         (s.g.h (names x).val + s.g.h (names y).val).main → WordRAM.sign z ≠ .gt)) := by
  let T : s.Sender → Nat → Int := fun x i => WordRelative.height sc s (fun _ => 0) x.val i
  let terms := pairTerms (names x) (names y) (names u) (names v)
  have align (c : WordRAM.Coord) :
      combination (centered h names decode) (pairTerms x y u v) c =
        ((decode c).map (combination T terms)).getD 0 := by
    cases k : decode c with
    | none => simp [centered,k,pairTerms,combination]
    | some i =>
      simp only [centered,k,Option.map_some,Option.getD_some,pairTerms,terms,combination,T]
      simp only [WordRelative.height,WordRelative.exact h,Int.zero_add]
  obtain ⟨z,p,run,fit,sign,budget⟩ :=
    WordRAM.compare_ok call pack tab (centered_bound h names decode) room
  rw [project_scan decode _ _ _ align, ordered] at sign
  refine ⟨z,p,run,fit,budget,?_⟩
  have spec := WordRadixTrace.pairScan_le h (fun _ => 0) (fun _ : Unit => s.ls.reverse)
    [()] (by simp) (fun _ => gram T s.ls.reverse) (by intro _ _; rfl)
    (names x) (names y) (names u) (names v)
  rw [scan_correct _ _ _ _ _ (by intro _ _; rfl)] at spec
  rw [sign]
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,terms,T,pairTerms] using spec

#print axioms compare_correct
end WordPairMachine
