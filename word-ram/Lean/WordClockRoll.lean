import WordClockQuote
import WordCPUOrigin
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


namespace Alarm
open WordClockMin (scan task role hgt falling first bid face score pair both)
open Stitch Reopen PortChart.Exit.RoundState
variable {α β γ η : Nat→Int} {X Y Z L R : Lex P} {g : Nat × Nat}
  {ok : Rotor.Ready sc u a} {D E : PortLedger.Record} {bill : Bill}
  {post : Sheet F P} {K : Nat}



def nextLegs (sc : Scalars P) (a : Sheet F P) (b : Bill) (legs : Lex P × Lex P) :=
  if b.ticks=1 then winLegs sc a.pre else legs

theorem Quote.basis (q : Quote sc u a X L R)
    (eq : post.line.desk.shelf.B=a.line.desk.shelf.B) : Quote sc u post X L R := by
  unfold Quote;rw [eq];exact q

/-- Instead of an insertion for a new comparison reference, carry the
two actual winning pointers across a debit. Never reinterpret a pre-edit
row by its newly allocated name. -/
theorem roll (h : Enabled T sc u a)
    (old : Quote sc u a (-WordClockMin.o a) L R)
    (tr : Debit ok D post E bill) :
    Quote sc u post (-WordClockMin.o post) (nextLegs sc a bill (L,R)).1
      (nextLegs sc a bill (L,R)).2 := by
  have stable := old.basis tr.basis
  have basis := tr.basis
  have rest := reached h.big h.even h.legal h.reached
  cases tr.event with
  | edit step _ =>
    have eq : WordClockMin.o (a.next _) = WordClockMin.o a - 0 :=
      (WordRelative.edit ok.state.mounted.st step).origin
    rw [eq,show WordClockMin.o a-0=WordClockMin.o a by grind only]
    exact stable
  | @join i j t d _ _ _ fr _ =>
    have eq : WordClockMin.o (a.fuse i j t d) = WordClockMin.o a-0 :=
      (WordRelative.responded ok.state.mounted.st fr (a.line.desk.route a.line.mark (a.line.desk.indexedFork i j))).origin
    rw [eq,show WordClockMin.o a-0=WordClockMin.o a by grind only]
    exact stable
  | rise => exact stable
  | @pulse δ c trail _ p =>
    have t := quoteWin (ok.before c) (rest.sweep trail) p.event.timed
    have e : WordClockMin.o (a.pre.shift δ) = WordClockMin.o a.pre - δ := rfl
    rw [e,show -(WordClockMin.o a.pre-δ)=δ-WordClockMin.o a.pre by grind only]
    exact t.basis (basis.trans trail.structural.2.2.2.2.1.symm)
  | @release δ l q t d k E c trail _ same names evt _ gate _ =>
    have t0 := quoteWin (ok.before c) (rest.sweep trail) evt.timed
    have e : WordClockMin.o (ok.spent c l δ t q) = WordClockMin.o a.pre - δ :=
      (WordRelative.release gate evt same names).origin
    rw [e,show -(WordClockMin.o a.pre-δ)=δ-WordClockMin.o a.pre by grind only]
    exact t0.basis (basis.trans trail.structural.2.2.2.2.1.symm)

theorem Quote.read (s : Quote sc u a X L R)
    (l : Resident sc (Ground u) V M dec m i L)
    (r : Resident sc (Ground u) V M dec m j R)
    (ord : ∀ c n,dec c=some n → n∈Ground u) :
    ∃ α β, V i=fill dec α ∧ V j=fill dec β ∧ Stamp (u:=u) sc a X (M i) (M j) α β := by
  obtain ⟨eq,α,β,h,g,cent⟩ := s
  subst X
  exact ⟨α,β,l.exactAux h ord,r.exactAux g ord,
    ⟨(Piece.mk h.1 l.main).add (Piece.mk g.1 r.main),cent⟩⟩

theorem Quote.branch (q : Quote sc u a X L R)
    {U V' : Lex P} (z : Quote sc u a Y U V')
    (p : TripleTable H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (pairTerms left middle right last))
    (snd : fetch code (next σ) = .branch digitRow compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Resident sc (Ground u) V M dec m (labelAt σ left) L)
    (aj : Resident sc (Ground u) V M dec m (labelAt σ middle) R)
    (ak : Resident sc (Ground u) V M dec m (labelAt σ right) U)
    (al : Resident sc (Ground u) V M dec m (labelAt σ last) V')
    (max : Small b (4*K))
    (room : Room b 4 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤Y then go (next σ) target else next (next σ),
        setup σ H (pairTerms left middle right last)⟩) q ∧
      q ≤ 113+387*r+77*w ∧ TripleTable (setup σ H (pairTerms left middle right last)) V M m r w K := by
  obtain ⟨_,_,li,lj,s⟩ := q.read ai aj ok
  obtain ⟨_,_,lk,ll,t⟩ := z.read ak al ok
  refine s.branch t p left middle right last target fst snd ord ⟨li,rfl⟩ ⟨lj,rfl⟩
    ⟨lk,rfl⟩ ⟨ll,rfl⟩ ?_ max room
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl|rfl|rfl)
  · exact ai.live
  · exact aj.live
  · exact ak.live
  · exact al.live

#print axioms roll
#print axioms Quote.branch
end Alarm
end WordRAM.Native
