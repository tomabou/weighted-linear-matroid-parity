import ForestTransport
import ParityEncounter

/-!
Instantiate ForestTransport on the *actual* singleton-line forest,
including every price update and discovery up to the first collision.
No integrality of the common offset is needed for the path reconstruction.
The last theorem starts at an arbitrary input, not at an abstract forest.
It concerns only the first encounter, not the later rebuild/merge loop.
-/
namespace ForestPlain
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityPricePlain
  ParityGrowthWave ParityPriceRead ParityGrowthSolve ForestTransport
variable {F P : Type} {u : Input F P} {B : List Nat} {h : Nat → Lex P}
  {s : State} {G : ParityBR.Graph Nat}

abbrev Sender (u : Input F P) (B : List Nat) (h : Nat → Lex P) (s : State) :=
  {x : Nat // (frame u B h s).role x = .plus}

def before (a : Law u B h G s) (k : Nat) : Option (Sender u B h s) :=
  match e : s.parent k with
  | none => none
  | some r => some ⟨r,(a.ok k r e).2.2.2.2.1⟩

def level (s : State) (k : Nat) := if s.parent k = none then 0 else s.depth k + 1

def piece (B : List Nat) (x : Nat) :=
  digit (x/2) (if source B (x/2) then sign B x else 2 * sign B (2*(x/2)))

theorem visible (x : Nat) : piece B x (x/2) ≠ 0 := by
  rw [piece,digit,ite_eq_left rfl]; simp only [sign]
  split <;> split <;> decide

theorem separates (a : Law u B h G s) (x y : Sender u B h s) (e : x.val/2 = y.val/2)
    (eq : ∀ i, piece B x.val i = piece B y.val i) : x = y := by
  apply Subtype.ext
  by_cases hs : source B (x.val/2) = true
  · apply sourceNe rfl e.symm hs
    simpa only [piece,digit,←e,hs,ite_true] using eq (x.val/2)
  have hx := ((plus u B h s _).mp x.property).2.resolve_left hs
  have hy := ((plus u B h s _).mp y.property).2
  rw [←e] at hy
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hx.1
  have g := (a.ok _ _ hr).2.2.1
  have := hx.2
  have := (hy.resolve_left hs).2
  omega

def forest (a : Law u B h G s) : Forest (Sender u B h s) Nat Nat where
  unit x := x.val / 2
  rank := level s
  parent := before a
  root := by
    intro k hp
    rw [before] at hp
    split at hp
    next e => simp [level,e]
    contradiction
  prior := by
    intro k r hp
    rw [before] at hp
    split at hp
    · contradiction
    next i e =>
      cases hp
      have lt := (a.ok _ _ e).2.2.2.2.2
      simp only [level,e,reduceCtorEq,↓reduceIte]
      split <;> omega
  owns k i := i = k ∧ (source B k = true ∨ s.parent k ≠ none)
  apart := fun _ _ _ ha hb => ha.1.symm.trans hb.1
  ls := ids u
  part x := piece B x.val
  used := by
    intro x i nz
    have hi : i = x.val/2 := Classical.byContradiction (fun ne => nz (ite_eq_right ne))
    obtain ⟨live,shape⟩ := (plus u B h s _).mp x.property
    exact ⟨⟨hi,shape.imp_right And.left⟩,hi.symm ▸ live⟩
  small := by
    intro x i
    simp only [piece,digit,sign]
    split <;> first | decide | (split <;> split <;> decide)
  separate := separates a
  empty := fun x hz => (visible x.val (hz _)).elim
  agree := by
    intro x y e pos i nx ny
    have hn : source B (x.val/2) ≠ true := by
      intro hs
      have np : s.parent (x.val/2) ≠ none := by
        intro hp
        simp [level,hp] at pos
      obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp np
      rw [(a.ok _ _ hr).2.1] at hs
      contradiction
    simp only [piece,←e,ite_eq_right hn]

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  {t : ParityInit.Table Nat F} {sc : Scalars P} {τ : Lex P}

omit [Field F] [DecidableEq F] in
theorem rootEnc (f : Form u sc t h τ) (x : Nat)
    (hx : x/2 ∈ ids u) (hs : source t.B (x/2) = true) :
    Enc sc (h x - ⟨0,-τ.aux⟩) (ParityRoute.code (piece t.B x) (ids u)) := by
  have a := f.src x hx hs
  have e : piece t.B x = ParityPriceDigits.digits t.B x := by
    rw [piece,ite_eq_left hs]; rfl
  rw [e,show ids u = List.range (ParityPriceDigits.count u) from rfl,
    ParityPriceDigits.digit_code u (List.mem_range.mp hx)]
  have eq := ParityPriceDigits.encoded u sc t.B x
  change Enc sc ((ParityGrowthEvent.base u sc t.B).h x) _ at eq
  rw [←a] at eq
  change ((h x).aux+τ.aux)+((h x).aux+τ.aux) = _ at eq
  change ((h x).aux- -τ.aux)+((h x).aux- -τ.aux) = _
  grind

omit [Field F] [DecidableEq F] in
theorem normalEnc (f : Form u sc t h τ) (k : Nat)
    (hk : k ∈ ids u) (hn : source t.B k = false) :
    Enc sc (h (2*k) + h (2*k+1))
      (ParityRoute.code (digit k (2*sign t.B (2*k))) (ids u)) := by
  have q : ParityPriceDigits.sign t.B (2*k+1) = sign t.B (2*k) := by
    simp only [ParityGrowth.source,ParityDefect.single,ParityCode.pair,sign,ParityPriceDigits.sign] at hn ⊢
    by_cases x : 2*k ∈ t.B <;> by_cases y : 2*k+1 ∈ t.B <;> simp_all
  have d := ParityPriceDigits.digit k _ 0 (2*sign t.B (2*k)) (List.mem_range.mp hk)
  rw [Nat.zero_add,←List.range_eq_range'] at d
  rw [f.ordinary k hk hn,ids,show digit k (2*sign t.B (2*k)) =
      (fun i => if i = k then 2*sign t.B (2*k) else 0) from rfl,d]
  have o := ParityPriceRead.add sc (ParityPriceDigits.encoded u sc t.B (2*k))
    (ParityPriceDigits.encoded u sc t.B (2*k+1))
  rw [show 2*k/2=k by omega,show (2*k+1)/2=k by omega,q] at o
  rw [Int.mul_assoc,show (2:Int)*(sign t.B (2*k)*32^k) =
    sign t.B (2*k)*32^k + sign t.B (2*k)*32^k by omega]
  exact o

theorem childEnc (a : Law u t.B h (graph u t h τ) s) (f : Form u sc t h τ)
    (x : Sender u t.B h s) {r : Nat} (hp : s.parent (x.val/2) = some r) :
    Enc sc (h x.val - h r) (ParityRoute.code (piece t.B x.val) (ids u)) := by
  obtain ⟨hk,hn,hgate,edge,_,lt⟩ := a.ok _ _ hp
  have diff : r/2 ≠ s.gate (x.val/2)/2 := by
    rw [hgate]; intro e; rw [e] at lt; omega
  have eq := ((crossing u diff).mp edge).2
  have hx := (((plus _ _ _ _ _).mp x.property).2.resolve_left (by rw [hn]; decide)).2
  have val : h x.val - h r = h (2*(x.val/2)) + h (2*(x.val/2)+1) := by
    rw [show h x.val - h r = h x.val + h (s.gate (x.val/2)) by grind]
    rcases other rfl hgate hx with ⟨p,q⟩|⟨q,p⟩
    · grind
    grind
  rw [val,piece,hn]
  exact normalEnc f _ hk hn

theorem steps (a : Law u t.B h (graph u t h τ) s) (f : Form u sc t h τ) :
    (forest a).Step sc (fun x => h x.val) (-τ.aux) := by
  intro x
  simp only [forest]
  have link : (before a (x.val/2)).map Subtype.val = s.parent (x.val/2) := by
    rw [before]; split <;> simp_all
  split
  next hp =>
    rw [hp] at link
    obtain ⟨hx,hp'⟩ := (plus u t.B h s _).mp x.property
    exact rootEnc f x.val hx (hp'.resolve_right (fun q => q.1 link.symm))
  next r hp => rw [hp] at link; exact childEnc a f x link.symm

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] {z : Result P}

def OnlySum (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  ∀ i j, ParityGuard.Strong (frame u t.B z.h z.forest) i j →
      (z.h i).aux + (z.h j).aux = 0 →
      (i = z.x ∧ j = z.y) ∨ (i = z.y ∧ j = z.x)

theorem selected (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z) :
    OnlySum u t z := by
  have eq := w.hit
  rw [ParityPriceScan.meeting u sc w.whole w.form w.law w.nn w.df] at eq
  have dis : ∀ i ∈ t.B, i ∉ t.N :=
    fun _ hi hj => (List.nodup_append.mp (v.part.nodup_iff.mp (ParityPad.nd u))).2.2 _ hi _ hj rfl
  obtain ⟨q,edge,_⟩ := ParitySenderScan.found _ _ dis eq
  have ht : (z.h z.x).aux + (z.h z.y).aux = 0 :=
    congrArg Lex.aux ((crossing u q.1).mp edge).2
  intro i j ij zero
  let I : Sender u t.B z.h z.forest := ⟨i,ij.2.1⟩
  let J : Sender u t.B z.h z.forest := ⟨j,ij.2.2⟩
  let X : Sender u t.B z.h z.forest := ⟨z.x,q.2.1⟩
  let Y : Sender u t.B z.h z.forest := ⟨z.y,q.2.2⟩
  let s := forest w.law
  let d := s.data (steps w.law w.form)
  have digits := d.pairAux (a := I) (b := J) (c := X) (e := Y) (zero.trans ht.symm)
  rcases ForestSidon.sidon s.model (a := I) (b := J) (c := X) (d := Y)
      ij.1 q.1 digits with h|h
  · exact .inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
  exact .inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

def Outcome (u : Input F P) : ParityEncounter.State F P → Prop
  | .solved ans => u.right ans
  | .merge t z => OnlySum u t z
  | .rebuild t z => OnlySum u t z
  | .failed => False

theorem fromInput (u : Input F P) (sc : Scalars P) :
    Outcome u (ParityEncounter.run u sc) := by
  have h := ParityEncounter.progress u sc
  cases e : ParityEncounter.run u sc with
  | failed => rw [e] at h; exact h
  | solved ans => rw [e] at h; exact h.2
  | merge t z => rw [e] at h; exact selected h.1.1 h.1.2.2.2
  | rebuild t z => rw [e] at h; exact selected h.1.1 h.1.2.2.2

#print axioms visible
#print axioms separates
#print axioms rootEnc
#print axioms normalEnc
#print axioms childEnc
#print axioms steps
#print axioms selected
#print axioms fromInput
end ForestPlain
