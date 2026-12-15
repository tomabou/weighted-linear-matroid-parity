import WordCPUAppend
import WordPriceInterior
import WordClockDispatch
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}

namespace Stitch
open ParityBud ParityRoute Reopen PortChart.Exit.RoundState
variable {K : Nat} {z d : Int} {row : Coord→Int}
    {s : Frontline F P} {v : Books P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
    {old : RoundState sc u s v routes storage} {δ : Lex P}
    {ls B : List Nat} {X Y O : Lex P} {α β γ : Nat→Int}

/-- Both operands are currently registered rows. The two exact integer
divisions (one on the primary and one per coordinate) are verified separately. -/
structure Formula (sc : Scalars P) (ls B : List Nat) (X Y O : Lex P) (α β : Nat→Int)
    (d : Int) (γ : Nat→Int) : Prop where
  byOneOrTwo : d=1 ∨ d=2
  exactPrice : -(X+Y) = if d=1 then O else O+O
  digits : ∀ l, -(α l+β l)=d*γ l
  tag : Tagged sc ls O γ
  centered : ∀ l, -14 ≤ γ l + mid B l ∧ γ l + mid B l ≤ 14

theorem Formula.plan (p : Formula sc ls B X Y O α β d γ)
    (ai : V i=fill dec α) (aj : V j=fill dec β)
    (v₁ : (WordSize.Axis.scalar sc).R X.main (M i))
    (v₂ : (WordSize.Axis.scalar sc).R Y.main (M j))
    (target : (WordSize.Axis.scalar sc).Small K O.main) :
    ∃ z, Piece sc ls O z γ ∧ Plan V M i j K d z (fill dec γ) := by
  obtain ⟨z,hz,fit⟩ := target
  refine ⟨z,⟨p.tag,hz⟩,p.byOneOrTwo,?_,?_,?_,fit⟩
  · let π := WordSize.Axis.scalar sc
    have e := π.neg (π.add v₁ v₂)
    change π.R (-(X+Y)).main _ at e
    rw [p.exactPrice] at e
    rcases p.byOneOrTwo with rfl|rfl
    · rw [ite_eq_left rfl] at e
      have := π.unique e hz
      omega
    rw [ite_eq_right (show (2:Int)≠1 by decide)] at e
    have := π.unique e (π.add hz hz)
    omega
  · intro c
    rw [ai,aj]
    cases h : dec c with
    | none => simp [fill,h]
    | some l => simpa [fill,h] using p.digits l
  intro c
  cases h : dec c with
  | none => simp [fill,h]
  | some l =>
    have := p.centered l
    have := center B l
    simp [fill,h];omega

theorem Formula.execute (p : Formula sc ls B X Y O α β d γ)
    (tab : TripleTable H V M m r w K) (left right dst : Adr) (lines : Lines code σ left right dst d)
    (ai : V (labelAt σ left)=fill dec α) (aj : V (labelAt σ right)=fill dec β)
    (v₁ : (WordSize.Axis.scalar sc).R X.main (M (labelAt σ left)))
    (v₂ : (WordSize.Axis.scalar sc).R Y.main (M (labelAt σ right)))
    (target : (WordSize.Axis.scalar sc).Small K O.main)
    (hi : labelAt σ left<m) (hj : labelAt σ right<m) (slot : labelAt σ dst=m)
    (cap : Small b (2*K)) (room : Room b 2 1 16 w) :
    ∃ z h g, Piece sc ls O z γ ∧ Run C I code ⟨σ,H⟩
      (.step ⟨next (next (next (next (next σ)))),
        ⟨h,g,(prep σ H left right dst d).env⟩⟩) (66+insertCost r w m 2) ∧
      TripleTable ⟨h,g,(prep σ H left right dst d).env⟩
        (putAt V m (fill dec γ)) (putAt M m z) (m+1) r w K := by
  obtain ⟨z,hz,plan⟩ := p.plan ai aj v₁ v₂ target
  obtain ⟨h,g,run,after⟩ := append (C:=C) (I:=I) tab left right dst lines plan hi hj slot cap room
  exact ⟨z,h,g,hz,run,after⟩

variable (e : RoundInvariant sc u s v routes storage)
def off (x : s.desk.s.Sender) := s.desk.s.g.h x.val - s.desk.s.origin
noncomputable def dig (x : s.desk.s.Sender) (l : Nat) := (cat e).tree.digit x l
noncomputable def sender (x : s.desk.s.Sender) (l : Nat) := dig e x l + dig e x l

theorem paired (x y : s.desk.s.Sender) (time : s.desk.s.g.h x.val+s.desk.s.g.h y.val=δ+δ) :
    Formula sc s.desk.s.ls s.desk.shelf.B (off x) (off y) (s.desk.s.origin-δ)
      (sender e x) (sender e y) 2 (fun l => -(dig e x l + dig e y l)) := by
  have enc (i : s.desk.s.Sender) : ParityPriceRead.Enc sc (off i)
      (ParityRoute.code (dig e i) s.desk.s.ls) := (cat e).tree.encode (cat e).equation i
  have h := negative (joined (enc x) (enc y))
  rw [show -(off x+off y)=(s.desk.s.origin-δ)+(s.desk.s.origin-δ) by unfold off;grind only] at h
  refine ⟨.inr rfl,?_,?_,h,?_⟩
  · simp [off];grind only
  · intro l;unfold sender;omega
  intro l
  have := common e x l
  have := common e y l
  unfold dig
  unfold near at *
  omega

theorem single (x : s.desk.s.Sender) (time : s.desk.s.g.h x.val+Y=δ)
    (hy : Tagged sc s.desk.s.ls Y β) (sm : ∀ l,-12≤β l ∧ β l≤12) :
    Formula sc s.desk.s.ls s.desk.shelf.B (off x) Y (s.desk.s.origin-δ)
      (sender e x) β 1 (fun l => -(sender e x l + β l)) := by
  have enc : ParityPriceRead.Enc sc (off x) (ParityRoute.code (dig e x) s.desk.s.ls) := (cat e).tree.encode (cat e).equation x
  have h := negative (joined (joined enc enc) hy)
  rw [show -((off x+off x)+(Y+Y))=(s.desk.s.origin-δ)+(s.desk.s.origin-δ) by unfold off;grind only] at h
  refine ⟨.inl rfl,?_,?_,h,?_⟩
  · simp [off];grind only
  · intro l;omega
  intro l
  have c := common e x l
  have := sm l
  unfold sender dig
  unfold near at c
  omega

theorem pairedHalves (x y : s.desk.s.Sender) (time : s.desk.s.g.h x.val+s.desk.s.g.h y.val=δ+δ) :
    Formula sc s.desk.s.ls s.desk.shelf.B (half sc (off x)) (half sc (off y)) (s.desk.s.origin-δ)
      (dig e x) (dig e y) 1 (fun l => -(dig e x l + dig e y l)) := by
  have p := paired e x y time
  refine ⟨.inl rfl,?_,fun l => by omega,p.tag,p.centered⟩
  have tx := halves sc (off x)
  have ty := halves sc (off y)
  unfold off at *
  rw [ite_eq_left rfl]
  grind only

open WordClockMin (task first scan face chosen pair bid paid hgt role)
variable (ok : Rotor.Ready sc u a)

abbrev snap := ok.state.toRoundInvariant

/-- Record actual source rows, *including* the physical winning pair
or winning cap, rather than using some co-minimal event. -/
inductive ArgsAt : Lex P → Lex P → (Nat→Int) → (Nat→Int) → Int → Prop
  | pair {i j : Nat} (win : (scan a).winner=some (i,j))
      (pi : role a i=.plus) (pj : role a j=.plus) :
    ArgsAt (off (s:=a.line) ⟨i,pi⟩) (off (s:=a.line) ⟨j,pj⟩)
      (sender (snap ok) ⟨i,pi⟩) (sender (snap ok) ⟨j,pj⟩) 2
  | idle {i j : Nat} {β : Nat→Int} (win : (scan a).winner=some (i,j))
      (pi : role a i=.plus) (pj : role a j=.idle)
      (tag : Tagged sc a.line.desk.s.ls (hgt a j) β) (sm : ∀l,-12 ≤ β l ∧ β l ≤ 12) :
    ArgsAt (off (s:=a.line) ⟨i,pi⟩) (hgt a j) (sender (snap ok) ⟨i,pi⟩) β 1
  | cap {k : Nat} {β : Nat→Int} (none : (scan a).winner=Option.none) (win : first a=some k)
      (pi : role a (bud a.book k)=.plus)
      (tag : Tagged sc a.line.desk.s.ls (a.book.p (tip a.book k)) β) (sm : ∀l,-4 ≤ β l ∧ β l ≤ 4) :
    ArgsAt (off (s:=a.line) ⟨bud a.book k,pi⟩) (a.book.p (tip a.book k))
      (sender (snap ok) ⟨bud a.book k,pi⟩) β 1

theorem selected (rest : Rest sc u a.line a.book) (time : a.time sc=some δ) :
    ∃ X Y α β d γ, ArgsAt ok X Y α β d ∧
      Formula sc a.line.desk.s.ls a.line.desk.shelf.B X Y (a.line.desk.s.origin-δ) α β d γ := by
  rw [(WordClockMin.dispatch ok).1,WordClockMin.chosen] at time
  rcases (WordClockMin.strict a).2 with ⟨_,w,_⟩|⟨⟨i,j⟩,_,_,_,w,_,l⟩
  · rw [w] at time
    cases c : first a with
    | none => simp [c] at time
    | some k =>
      have m := c
      rw [WordClockMin.stable] at m
      obtain ⟨mk,f,_⟩ := Books.won m
      have pi := (paid ok mk f).1
      obtain ⟨_,pos⟩ := ok.state.folios.indexed k mk
      obtain ⟨β,tag,sm⟩ := tipTag pos.fact
      rw [←ok.state.folios.correspon.labels] at tag
      simp only [c,Option.map_some,Option.some.injEq,WordClockMin.face] at time
      refine ⟨_,_,_,_,_,_,.cap w c pi tag sm, single (snap ok) _ ?_ tag (fun l => by have := sm l;omega)⟩
      change hgt a (bud a.book k)+a.book.p (tip a.book k)=δ
      grind only
  have pi : role a i=.plus := l.plus
  rw [w] at time
  simp only [Option.map_some,Option.some.injEq,WordClockMin.pair,WordClockMin.score,WordClockMin.both] at time
  rcases l.other with pj|pj
  · have pj : role a j=.plus := pj
    simp only [pi,pj,decide_true,true_and,ite_true] at time
    refine ⟨_,_,_,_,_,_,.pair w pi pj,paired (snap ok) _ _ ?_⟩
    change hgt a i+hgt a j=δ+δ
    have := halves sc (hgt a i-WordClockMin.o a+(hgt a j-WordClockMin.o a))
    grind only
  have pj : role a j=.idle := pj
  have mj : j∈a.line.desk.shelf.axes := l.right
  obtain ⟨_,tag,sm⟩ := idleSmall (snap ok) rest mj pj
  rw [←ok.state.folios.correspon.labels] at tag
  simp [pi,pj] at time
  refine ⟨_,_,_,_,_,_,.idle w pi pj tag sm, single (snap ok) _ ?_ tag sm⟩
  change hgt a i+hgt a j=δ
  grind only

#print axioms Formula.execute
#print axioms selected
end Stitch
end WordRAM.Native
