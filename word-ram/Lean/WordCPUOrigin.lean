import WordCPUScore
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

variable {ok : Rotor.Ready sc u a} {D E : PortLedger.Record} {bill : Bill}
    {post : Sheet F P} {n : Nat}

/-- The winner formula is a recipe for the new origin of the *actual*
post-state, including release with an immediate latch. -/
theorem charged (rest : Rest sc u a.line a.book)
    (tr : Debit ok D post E bill) (tick : 0<bill.ticks) :
    ∃ c X Y α β d γ, ArgsAt (ok.before c) X Y α β d ∧
      Formula sc a.pre.line.desk.s.ls a.pre.line.desk.shelf.B X Y post.line.desk.s.origin α β d γ := by
  cases tr.event with
  | edit | join | rise => exact False.elim ((Nat.lt_irrefl 0) tick)
  | pulse c trail _ p =>
    obtain ⟨_,_,_,_,_,_,args,fo⟩ := selected (ok.before c) (rest.sweep trail) p.event.timed
    exact ⟨c,_,_,_,_,_,_,args,fo⟩
  | release c trail _ same names evt _ gate _ =>
    obtain ⟨_,_,_,_,_,_,args,fo⟩ := selected (ok.before c) (rest.sweep trail) evt.timed
    rw [←(WordRelative.release gate evt same names).origin] at fo
    exact ⟨c,_,_,_,_,_,_,args,fo⟩

theorem onRun (h : Enabled T sc u a)
    (input : WordSize.Axis.Integers sc u W) (size : WordSize.maxPrice u W ≤ K)
    (step : ok.step=some post)
    (tr : Debit ok D post E bill) (tick : 0<bill.ticks) :
    ∃ c X Y α β d γ, ArgsAt (ok.before c) X Y α β d ∧
      Formula sc a.pre.line.desk.s.ls a.pre.line.desk.shelf.B X Y post.line.desk.s.origin α β d γ ∧
      (WordSize.Axis.scalar sc).Small K post.line.desk.s.origin.main := by
  obtain ⟨c,_,_,_,_,_,_,args,fo⟩ := charged (reached h.big h.even h.legal h.reached) tr tick
  exact ⟨c,_,_,_,_,_,_,args,fo,(WordSize.localBound h.big h.even h.legal input (h.move step).reached).2.1.mono size⟩

open WordClockMin (scan role hgt first)

/-- No canonical choice or representation witness in the machine:
the directory only needs to name the two selected live prices. -/
def readout (a : Sheet F P) : Lex P × Lex P × Int :=
  let origin := a.line.desk.s.origin
  match (scan a).winner with
  | some (i,j) =>
    if role a j=.plus then (hgt a i-origin,hgt a j-origin,2)
    else (hgt a i-origin,hgt a j,1)
  | none =>
    let k := (first a).getD 0
    (hgt a (bud a.book k)-origin,a.book.p (tip a.book k),1)

theorem ArgsAt.values (p : ArgsAt ok X Y α β d) : readout a=(X,Y,d) := by
  cases p with
  | pair win _ pj => simp [readout,win,pj,off,WordClockMin.hgt]
  | idle win _ pj _ _ => simp [readout,win,pj,off,WordClockMin.hgt]
  | cap no win _ _ _ => simp [readout,no,win,off,WordClockMin.hgt]

def Thin (sc : Scalars P) (ls : List Nat) (X : Lex P) (α : Nat→Int) :=
  Tagged sc ls X α ∧ ∀ i,-12 ≤ α i ∧ α i ≤ 12

theorem thinOff (x : a.line.desk.s.Sender) :
    Thin sc a.line.desk.s.ls (off x) (sender (snap ok) x) := by
  have enc : ParityPriceRead.Enc sc (off x) (ParityRoute.code (dig (snap ok) x) a.line.desk.s.ls) :=
    (cat (snap ok)).tree.encode (cat (snap ok)).equation x
  refine ⟨joined enc enc,fun l => ?_⟩
  have := (cat (snap ok)).tree.bounded x l
  unfold sender dig;omega

theorem ArgsAt.thin (p : ArgsAt ok X Y α β d) :
    Thin sc a.line.desk.s.ls X α ∧ Thin sc a.line.desk.s.ls Y β := by
  cases p with
  | pair => exact ⟨thinOff (ok:=ok) _,thinOff (ok:=ok) _⟩
  | idle _ _ _ tag sm => exact ⟨thinOff (ok:=ok) _,tag,sm⟩
  | cap _ _ _ tag sm => exact ⟨thinOff (ok:=ok) _,tag,fun l => by have := sm l;omega⟩

theorem uniqueAux (u₁ : Tagged sc ls X α) (u₂ : Tagged sc ls X β)
    (close : ∀l,-31 ≤ α l-β l ∧ α l-β l ≤ 31) {l : Nat} (ml : l∈ls) : α l=β l := by
  have tg := joined u₁ (negative u₂)
  rw [show X+X+-(X+X)=0 by grind only] at tg
  have zero : ParityPriceRead.read sc 0=0 := by
    have h := ParityPriceRead.negative sc 0
    rw [show -(0 : Lex P)=0 by grind only] at h
    omega
  have code := (ParityPriceRead.decode sc tg).symm.trans zero
  let g := fun l => α l + -β l
  have small : small32 g ls.reverse := fun d _ => by unfold g;have := close d;omega
  have e : lexSign g ls.reverse=.eq := by
    rw [radix_agrees _ _ small,horner_reverse]
    change sign32 (ParityRoute.code g ls)=.eq
    rw [show ParityRoute.code g ls=0 from code]
    rfl
  have := (lexSign_eq _ _).mp e l (List.mem_reverse.mpr ml)
  unfold g at this;omega

structure Resident (sc : Scalars P) (ls : List Nat) (V : Store) (M : Nat→Int) (dec : Coord → Option Nat)
    (m i : Nat) (X : Lex P) : Prop where
  live : i<m
  main : (WordSize.Axis.scalar sc).R X.main (M i)
  aux : ∃ β,Tagged sc ls X β ∧ (∀ l,-16≤β l ∧ β l≤16) ∧ V i=fill dec β

theorem Resident.exactAux (p : Resident sc ls V M dec m i X) (small : Thin sc ls X α)
    (order : ∀ c l,dec c=some l → l∈ls) : V i=fill dec α := by
  obtain ⟨β,tag,b,h⟩ := p.aux
  rw [h];funext c
  cases e : dec c with
  | none => simp [fill,e]
  | some l =>
    simp only [fill,e,Option.map_some,Option.getD_some]
    exact uniqueAux tag small.1 (fun j => by have := b j;have := small.2 j;omega) (order c l e)

/-- Each layout premise is specific to the selected input slots and the
next free slot. Neither the winner price nor any hidden price is loaded
as a constant by this CPU fragment. -/
structure Layout (sc : Scalars P) (a : Sheet F P) (code : List Code) (σ : State b f)
    (V : Store) (M : Nat→Int) (dec : Coord → Option Nat) (m : Nat)
    (left right dst : Adr) : Prop where
  lines : Lines code σ left right dst (readout a).2.2
  slot : labelAt σ dst=m
  support : ∀ c l,dec c=some l → l∈a.line.desk.s.ls
  l : Resident sc a.line.desk.s.ls V M dec m (labelAt σ left) (readout a).1
  r : Resident sc a.line.desk.s.ls V M dec m (labelAt σ right) (readout a).2.1

theorem Resident.grow (p : Resident sc ls V M dec m i X) (row : Coord→Int) (z : Int) :
    Resident sc ls (putAt V m row) (putAt M m z) dec (m+1) i X := by
  obtain ⟨β,t,b,e⟩ := p.aux
  refine ⟨Nat.lt_succ_of_lt p.live,?_,β,t,b,?_⟩
  · rw [before _ _ p.live];exact p.main
  rw [before _ _ p.live];exact e

theorem tick (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (size : WordSize.maxPrice u W ≤ K) (step : ok.step=some post)
    (tr : Debit ok D post E bill) (clock : 0<bill.ticks)
    (table : TripleTable H V M m r w K)
    {left right dst : Adr} (present : Layout sc a.pre code σ V M dec m left right dst)
    (cap : Small b (2*K)) (room : Room b 2 1 16 w) :
    ∃ z γ H', Run C I code ⟨σ,H⟩
      (.step ⟨next (next (next (next (next σ)))),H'⟩) (66+insertCost r w m 2) ∧
      TripleTable H' (putAt V m (fill dec γ)) (putAt M m z) (m+1) r w K ∧
      Resident sc post.line.desk.s.ls (putAt V m (fill dec γ)) (putAt M m z) dec (m+1) m
        post.line.desk.s.origin ∧
      (∀l,-14≤γ l + mid post.line.desk.shelf.B l ∧ γ l + mid post.line.desk.shelf.B l ≤14) ∧
      66+insertCost r w m 2 ≤ 70+34*WordBudget.insert (r*w) r m 3 := by
  obtain ⟨c,X,Y,α,β,d,γ,args,fo,small⟩ := onRun h input size step tr clock
  have lines := present.lines
  have l := present.l
  have t := present.r
  rw [args.values] at lines l t
  obtain ⟨z,g,e,reg,run,after⟩ := fo.execute (C:=C) (I:=I) table left right dst lines
    (l.exactAux args.thin.1 present.support) (t.exactAux args.thin.2 present.support)
    l.main t.main small l.live t.live present.slot cap room
  have labels : post.line.desk.s.ls=a.pre.line.desk.s.ls :=
    tr.after.state.folios.correspon.labels.trans (ok.before c).state.folios.correspon.labels.symm
  have eq : post.line.desk.shelf.B=a.pre.line.desk.shelf.B := by
    rw [tr.basis]
    cases tr.event with
    | edit | join | rise => exact False.elim ((Nat.lt_irrefl 0) clock)
    | pulse _ trail _ _ | release _ trail _ _ _ _ _ _ _ => exact trail.structural.2.2.2.2.1.symm
  refine ⟨z,γ,_,run,after,?_,?_,?_⟩
  · rw [labels]
    refine ⟨Nat.lt_succ_self _,?_,γ,reg.aux,?_,ite_eq_left rfl⟩
    · rw [show putAt M m z m=z from ite_eq_left rfl]; exact reg.main
    intro j;have := fo.centered j;have := center a.pre.line.desk.shelf.B j;omega
  · rw [eq];exact fo.centered
  have bound := register_price r w m 2
  change insertCost r w m 2 ≤ 4+34*WordBudget.insert (r*w) r m 3 at bound
  omega

#print axioms tick
#print axioms uniqueAux
end Stitch
end WordRAM.Native
