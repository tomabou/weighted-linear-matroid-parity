import WordLowSeedFull
import WordBootWeightSpec
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

variable {d t₀ : Bid} {x : Ctrl F P} {wgt : Nat→Int}

open Source
open PortChart (fromResume fullStart)


theorem top_strict (a : Written sc u x (grand u)) (o : Offer u d.line d.top d.mate)
    (q : Offer u t₀.line t₀.top t₀.mate) (gt : t₀.top < d.top) :
    (score u x d).aux < (score u x t₀).aux := by
  change (PortEvent.digit x d.line - PortEvent.digit x (ParityPriceDigits.count u+d.top)) +
    (PortEvent.digit x d.line - PortEvent.digit x (ParityPriceDigits.count u+d.mate)) <
    (PortEvent.digit x t₀.line - PortEvent.digit x (ParityPriceDigits.count u+t₀.top)) +
    (PortEvent.digit x t₀.line - PortEvent.digit x (ParityPriceDigits.count u+t₀.mate))
  have lt := o.line
  have le := q.line
  have et := q.down
  have cap (a : Nat) (hi : a < u.m) : ParityPriceDigits.count u+a < grand u := by unfold grand;omega
  have dl := posDigit a (show t₀.line < grand u by unfold grand;omega)
  have m := posDigit a (cap _ o.col)
  have z := fourDigits a (cap _ o.row) (a:=d.line) (b:=d.line)
    (c:=ParityPriceDigits.count u+t₀.top) (d:=ParityPriceDigits.count u+t₀.mate)
    (by omega) (by omega) (by omega) (by omega)
  grind

theorem aux_inj (a : Written sc u x (grand u)) (o : Offer u d.line d.top d.mate)
    (q : Offer u t₀.line t₀.top t₀.mate) (eq : (score u x d).aux=(score u x t₀).aux) :
    d=t₀ := by
  have same : d.top=t₀.top := by
    by_cases v : t₀.top<d.top
    · have := top_strict a o q v;grind
    by_cases z : d.top<t₀.top
    · have := top_strict a q o z;grind
    omega
  have lt := o.line
  have le := q.line
  have cap (a : Nat) (hi : a < u.m) : ParityPriceDigits.count u+a < grand u := by unfold grand;omega
  change (PortEvent.digit x d.line - PortEvent.digit x (ParityPriceDigits.count u+d.top)) +
    (PortEvent.digit x d.line - PortEvent.digit x (ParityPriceDigits.count u+d.mate)) =
    (PortEvent.digit x t₀.line - PortEvent.digit x (ParityPriceDigits.count u+t₀.top)) +
    (PortEvent.digit x t₀.line - PortEvent.digit x (ParityPriceDigits.count u+t₀.mate)) at eq
  rw [same] at eq
  have same' : d.mate=t₀.mate := by
    by_cases e : t₀.mate<d.mate
    · have dl := posDigit a (show t₀.line < grand u by unfold grand;omega)
      have z := fourDigits a (cap _ o.col) (a:=d.line) (b:=d.line)
        (c:=ParityPriceDigits.count u+t₀.mate) (d:=t₀.line) (by omega) (by omega) (by omega) (by omega)
      grind
    by_cases e' : d.mate<t₀.mate
    · have dl := posDigit a (show d.line < grand u by unfold grand;omega)
      have z := fourDigits a (cap _ q.col) (a:=t₀.line) (b:=t₀.line)
        (c:=ParityPriceDigits.count u+d.mate) (d:=d.line) (by omega) (by omega) (by omega) (by omega)
      grind
    omega
  rw [same'] at eq
  have dir : PortEvent.digit x d.line = PortEvent.digit x t₀.line := by grind
  have h₁ := (WordBootRank.line_order a lt le).mp (by rw [dir];exact Std.le_refl _)
  have h₂ := (WordBootRank.line_order a le lt).mp (by rw [dir];exact Std.le_refl _)
  cases d;cases t₀;grind

theorem score_same (a : Written sc u x (grand u)) (b₁ : Written sc u y (grand u))
    (o : Offer u d.line d.top d.mate) : score u x d=score u y d := by
  have same (k : Nat) (l : k<grand u) : pairPrice x k=pairPrice y k := by
    unfold pairPrice
    rw [(a _ l).1,(a _ l).2,(b₁ _ l).1,(b₁ _ l).2]
  have l := o.line
  have g := o.row
  have m := o.col
  unfold score gap
  rw [same _ (show d.line<grand u by unfold grand;omega),
      same _ (show ParityPriceDigits.count u+d.top<grand u by unfold grand;omega),
      same _ (show ParityPriceDigits.count u+d.mate<grand u by unfold grand;omega)]

theorem unique (a : Written sc u x (grand u)) (b₁ : Written sc u y (grand u))
    (p : Winner u x d) (q : Winner u y t₀) : d=t₀ := by
  have v : score u x d ≤ score u x t₀ := p.least _ _ _ q.offer.toMinor
  have u : score u y t₀ ≤ score u y d := q.least _ _ _ p.offer.toMinor
  rw [←score_same a b₁ q.offer,←score_same a b₁ p.offer] at u
  exact aux_inj a p.offer q.offer (congrArg Lex.aux (Std.le_antisymm v u))

#print axioms unique

structure ABI (u : Input F P) (d : Bid) (ρ : Env b) : Prop extends Header ρ (grand u) (span u) where
  line : atReg ρ .seen d.line
  top : atReg ρ .hit d.top
  mate : atReg ρ .blk d.mate
  cols : atReg ρ .width (lim u)
  rank : atReg ρ .blocks u.m

structure Orders (u : Input F P) (x : Ctrl F P) (h : Mem b) : Prop where
  order : ∀ j<lim u, ∀ l<lim u,
    mass h j ≤ mass h l ↔ x.value (PortController.slot j)≤x.value (PortController.slot l)
  room : ∀ j<lim u, ∀ l<lim u, Fits b (mass h j - mass h l)

theorem orders (a : Written sc u x (grand u)) (h₀ : WordBootWeightSpec.weightsOK u sc wgt)
    (lines : ∀ j<lim u, get h .digit j 0 0 = WordBootWeightSpec.line u wgt j)
    (room : ∀ j<lim u, ∀ l<lim u, Fits b (get h .digit j 0 0 - get h .digit l 0 0)) :
    Orders u x h := by
  refine ⟨?_,room⟩
  intro j hj l hl
  unfold mass
  rw [lines j hj,lines l hl,WordBootWeightSpec.exact_order h₀ a hj hl]

theorem orders_move (a : Written J.sc J.u x (grand J.u)) (ord : Orders J.u x h) :
    Weights J h := by
  refine ⟨?_,ord.room⟩
  intro j hj l hl
  have b₁ := writtenStart J
  have h₁ : j<grand J.u := by unfold grand;omega
  have h₂ : l<grand J.u := by unfold grand;omega
  rw [ord.order _ hj _ hl,(a _ h₁).1,(a _ h₂).1,(b₁ _ h₁).1,(b₁ _ h₂).1]

theorem bridge (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (front back : List Code) (space : Small b (front.length+34))
    (a : Written sc u x (grand u)) (win : Winner u x d)
    (s : ABI u d file.env) (price : Orders u x file.main)
    (pos : Position u σ 0 0 k m) (size : labelAt σ (.reg 6)=u.m)
    (room : Small b ((u.m+1)*span u+2)) (data : Matrix C u σ) (high : span u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds u ∧ ABI u d out.env ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  obtain ⟨pre,h,y,j,tr,rem,pc,fresh⟩ :=
    fullStart T PortChart.PriceBank.program 4 [] sc legal even big PortChart.PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) rem
  let D := fromResume T h legal even
  have eq : (seed ok).x=initialSheet T sc u (WordRelative.trim D y) := by
    change initialSheet T sc u (Source.clean u (boot T sc u))=_
    rw [e];rfl
  rw [eq]
  have ready := WordRelative.normalized (PortWeighted.started pc fresh)
  have dd : d=D.d := unique a (writtenStart D) win D.start.first.optimal
  subst d
  have en : Gate.Start D file.env := ⟨s.toHeader,s.line,s.top,s.mate,s.cols,s.rank⟩
  obtain ⟨_,_,_,run,cost,regs,rest⟩ :=
    from_loaded (I:=I) ready front back space en (orders_move a price) pos size room data high
  exact ⟨_,_,_,run,cost,⟨regs.toHeader,regs.line,regs.top,regs.mate,regs.cols,regs.rank⟩,rest⟩

#print axioms bridge
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
