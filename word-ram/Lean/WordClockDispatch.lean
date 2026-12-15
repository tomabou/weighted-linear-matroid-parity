import WordClockMin
namespace WordClockMin
open WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : TensorBlocks.Table} {f : Nat × Nat} {v0 : Lex P}
  {routes : Nat → List Nat} {storage : Nat → Nat → List Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


abbrev scan (x : Sheet F P) := (FiveScanFast.run (task x)).1
abbrev read (x : Sheet F P) (g : Nat × Nat) := FiveScan.lookup (task x) g

def face (x : Sheet F P) (k : Nat) :=
  hgt x (Reopen.bud x.book k)-o x+x.book.p (Reopen.tip x.book k)

theorem paid (ok : Rotor.Ready sc u x) (m : k∈x.book.cs) (f : falling x k=true) :
    role x (Reopen.bud x.book k)=.plus ∧ face x k=bid x k := by
  have st := ok.state.mounted.st
  let B := Reopen.bud x.book k
  let D := Reopen.tip x.book k
  have tag : x.line.mark (x.line.desk.s.g.block B)=some B ∧ role x B=.plus := st.flag m f
  have eq : hgt x B=x.book.p B := WordRelative.naked st tag.2 tag.1
  have sum : x.book.p B + x.book.p D = x.book.q k := by
    have val := st.escrow.due k m
    unfold B D Reopen.bud Reopen.tip
    split <;> grind
  refine ⟨tag.2,?_⟩
  change hgt x B-o x+x.book.p D=x.book.q k-o x
  grind only

def chosen (sc : Scalars P) (x : Sheet F P) :=
  match (scan x).winner with
  | none => (first x).map (face x)
  | some g => some (pair sc x g)

theorem strict (x : Sheet F P) :
    (∀ p∈(scan x).misses, read x p=0) ∧
      ((FiveScan.order (task x)=(scan x).misses ∧ (scan x).winner=none ∧
         (scan x).time=x.cap) ∨
       ∃ p tail, FiveScan.order (task x)=(scan x).misses++p::tail ∧
         read x p≠0 ∧ (scan x).winner=some p ∧
         (scan x).time=some (FiveScan.due (task x) p) ∧
         FiveScan.Listed (task x) p) := by
  unfold scan
  rw [(FiveScanFast.agree _).1,(FiveScan.verified _).1]
  have r := FiveScan.receipt (task x) (FiveScan.order (task x))
  refine ⟨r.1,?_⟩
  rcases r.2 with a|⟨p,tail,eq,v,h,t⟩
  · exact .inl a
  exact .inr ⟨p,tail,eq,v,h,t,(FiveScan.listed _).mp (by rw [eq];simp)⟩

theorem dispatch (ok : Rotor.Ready sc u x) :
    x.time sc=(chosen sc x).map (fun z => o x+z) ∧
    (∀ t, x.time sc=some t → (x.cap=some (t+t) ↔ (scan x).winner=none)) := by
  have ident : x.time sc=(scan x).time.map (half sc) := rfl
  rcases (strict x).2 with ⟨_,w,v⟩|⟨p,tail,_,_,w,v,l⟩
  · rw [ident,v,chosen,w,stable]
    unfold Sheet.cap Books.cap
    cases m : x.book.winner x.line.desk x.line.mark with
    | none => simp
    | some k =>
      obtain ⟨mk,f,_⟩ := Books.won m
      simp only [Option.map_some,Option.some.injEq,(paid ok mk f).2,bid]
      have := halves sc (x.book.q k+x.book.q k)
      grind only
  · rw [ident,v,chosen,w,scaled sc]
    simp only [Option.map_some,Option.some.injEq]
    have hv := halves sc (o x+pair sc x p+(o x+pair sc x p))
    have early : ∀ t, x.cap=some t → o x+pair sc x p+(o x+pair sc x p)<t := by
      rw [←scaled sc];exact l.early
    grind only

#print axioms strict
#print axioms dispatch
end WordClockMin

