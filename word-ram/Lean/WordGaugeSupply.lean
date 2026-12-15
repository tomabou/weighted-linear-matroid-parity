import WordGaugeEmit
import WordQuadEvent
/-! The materialized contact source consists solely of old heights and
old tip prices (both in balanced low limbs), plus two bounded mask edits.
No source is re-read from an auxiliary scalar inside the candidate loop. -/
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

variable {p q : Lex P} {f t : Nat→Int} {a e : Nat}

theorem Shadow.add (s : Shadow sc n p f) (r : Shadow sc n q t) :
    Shadow sc n (p+q) (fun i=>f i+t i) := by
  obtain ⟨z,l,w⟩ := s
  obtain ⟨d,m,z'⟩ := r
  refine ⟨_,?_,w.add z'⟩
  rw [show p+q+(p+q)=p+p+(q+q) by grind only]
  exact ParityPriceRead.add sc l m

theorem Shadow.zero (sc : Scalars P) (n : Nat) :
    Shadow sc n 0 (fun _=>0) := by
  refine ⟨0,?_,fun _=>0,rfl,?_⟩
  · rw [Enc,IntModule.zero_zsmul]
    change ((0:P)+0)+(0+0)=0;grind only
  intro;intro;rfl

def quotient (z : Int) : Nat→Int
  | 0 => z
  | i+1 => (quotient z i+16)/32

theorem represent (q : WordRelative.Quad sc (List.range n) p) :
    ∃ f,Shadow sc n p f ∧ ∀i≤n,(f i).natAbs≤16 := by
  obtain ⟨f,v⟩ := q
  let z := code f (List.range n)
  let u := quotient z
  refine ⟨fun i=>WordRelative.balanced (u i),⟨z,v,u,rfl,?_⟩,?_⟩
  · intro i _
    change quotient z i=WordRelative.balanced (quotient z i)+32*quotient z (i+1)
    rw [quotient,WordRelative.balanced];omega
  intro i _
  dsimp only [WordRelative.balanced];omega

/-- Old R and P slots can be arbitrary balanced low limbs, not specific
numerical representatives. This is a static relation, not a claim that
a dense set of active limbs may be reconstructed per event. -/
structure Old (sc : Scalars P) (n : Nat) (w : Books P)
    (R P₀ : Nat→Nat→Int) : Prop where
  heights : ∀i,Shadow sc n (H w i) (R i)
  prices : ∀i,Shadow sc n (w.p i) (P₀ i)
  smallR : ∀i,∀d≤n,(R i d).natAbs≤16
  smallP : ∀i,∀d≤n,(P₀ i d).natAbs≤16

theorem old_exists (s : WordRelative.Table sc (List.range n) w) :
    ∃ R P₀,Old sc n w R P₀ := by
  let r := fun i=>represent (s.price i)
  let p := fun i=>represent (s.raw i)
  exact ⟨fun i=>Classical.choose (r i),fun i=>Classical.choose (p i),
    fun i=>(Classical.choose_spec (r i)).1,fun i=>(Classical.choose_spec (p i)).1,
    fun i=>(Classical.choose_spec (r i)).2,fun i=>(Classical.choose_spec (p i)).2⟩

open RoundState.Rotor (Sheet)
theorem safe_old {s : Sheet F P} (p : WordRelative.Safe sc u s) :
    ∃ R P₀,Old sc (grand u) s.harvest.ledger R P₀ := old_exists p.toTable

variable {R P₀ : Nat→Nat→Int}

/-- Bounded update fields for a whole slot. `+2d−2a` are the two mask
contributions; the target alone also has a doubled old price debit. -/
structure Five where
  source : Nat→Int
  origin : Nat→Int
  fee : Nat→Int
  change : Nat→Int
  anchor : Nat→Int

def Five.word (b : Five) (i : Nat) :=
  b.source i-b.origin i-(b.fee i+b.fee i)+(b.change i+b.change i)-
    (b.anchor i+b.anchor i)
def Five.Valid (n : Nat) (b : Five) :=
  ∀i≤n,(b.source i).natAbs≤16 ∧ (b.origin i).natAbs≤16 ∧
    (b.fee i).natAbs≤16 ∧ (b.change i).natAbs≤2 ∧ (b.anchor i).natAbs≤2

theorem Five.size {b : Five} (s : b.Valid n) (i : Nat) (m : i≤n) :
    (b.word i).natAbs≤127 := by
  obtain ⟨u,v,w,p,q⟩ := s _ m
  unfold Five.word;omega

def zeroRow : Five := ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩

def axisRow (n : Nat) (h : Harvest F P) (R : Nat→Nat→Int) (A y : Nat) (f : Nat→Int) : Five :=
  ⟨R y,R (tip h.ledger A),fun _=>0,pad n f,pad n (h.shiftDigits A)⟩

def keyRow (n : Nat) (h : Harvest F P) (R P₀ : Nat→Nat→Int) (A k : Nat) : Five :=
  ⟨R (tip h.ledger k),R (tip h.ledger A),P₀ (tip h.ledger k),
    pad n (fun i=> -h.shiftDigits k i),pad n (h.shiftDigits A)⟩

theorem padBound (s : WordOf sc n p f m) (i : Nat) : (pad n f i).natAbs≤m := by
  rw [pad];split
  · exact s.1 i
  exact Nat.zero_le _

theorem axisRow_exact (a : h.Contact sc u) (old : Old sc (grand u) h.ledger R P₀)
    (m : k∈h.board.cs) (on : (reserve h.board).sets k x=true)
    (top : root (reserve h.board) x=k) (s : Shape (u:=u) h k x y f) :
    let b := axisRow (grand u) h R k y f
    b.Valid (grand u) ∧ Shadow sc (grand u) (center (reserve h.board) x) b.word := by
  have move := s.difference a m on
  have z := shift a m
  refine ⟨fun i l=>⟨old.smallR _ _ l,old.smallR _ _ l,Nat.zero_le _,
    padBound move i,padBound z i⟩,?_⟩
  have val := (((old.heights y).minus (old.heights (tip h.ledger k))).add move.shadow).minus z.shadow
  have eq : H h.ledger y-H h.ledger (tip h.ledger k)+
      (H (reserve h.board) x-H h.ledger y)-delta h k = center (reserve h.board) x := by
    rw [center,top,deltaStartContact a m,(Docket.originalContact a).fromTip m]
    unfold delta;grind only
  rw [eq] at val
  unfold Five.word
  simpa only [axisRow,Int.zero_add,Int.sub_zero] using val

theorem keyRow_exact (a : h.Contact sc u) (old : Old sc (grand u) h.ledger R P₀)
    (m : k∈h.board.cs) (mk : j∈h.board.cs)
    (top : root (reserve h.board) (tip (reserve h.board) j)=k) :
    let b := keyRow (grand u) h R P₀ k j
    b.Valid (grand u) ∧ Shadow sc (grand u) (target (reserve h.board) j) b.word := by
  have move := (shift a mk).negative
  have z := shift a m
  refine ⟨fun i l=>⟨old.smallR _ _ l,old.smallR _ _ l,old.smallP _ _ l,
    padBound move i,padBound z i⟩,?_⟩
  have fee := old.prices (tip h.ledger j)
  have val := ((((old.heights (tip h.ledger j)).minus (old.heights (tip h.ledger k))).minus
    (fee.add fee)).add move.shadow).minus z.shadow
  have eq : H h.ledger (tip h.ledger j)-H h.ledger (tip h.ledger k)-
      (h.ledger.p (tip h.ledger j)+h.ledger.p (tip h.ledger j))+
      -delta h j-delta h k=target (reserve h.board) j := by
    rw [target,center,top,deltaStartContact a m,
      (Docket.vault a.vault).fromTip (a.annotation.rosterOrder.mem_iff.mpr mk),
      deltaStartContact a mk,deltaTipContact a mk,
      (Docket.originalContact a).fromTip m,(Docket.originalContact a).fromTip mk]
    unfold delta;grind only
  rw [eq] at val
  exact val


/-- One descriptor per label, not one per axis-cut incidence. -/
inductive Source (u : Input F P) (h : Harvest F P) (R P₀ : Nat→Nat→Int) :
    Label→Five→Prop
  | omitSlot (l : Label) (off : ¬Live (reserve h.board) l) : Source u h R P₀ l zeroRow
  | axis (x y : Nat) (f : Nat→Int)
      (live : Live (reserve h.board) (.inl x))
      (s : Shape (u:=u) h (root (reserve h.board) x) x y f) :
      Source u h R P₀ (.inl x) (axisRow (grand u) h R (root (reserve h.board) x) y f)
  | key (k : Nat) (m : k∈(reserve h.board).cs) :
      Source u h R P₀ (.inr k) (keyRow (grand u) h R P₀
        (root (reserve h.board) (tip (reserve h.board) k)) k)

theorem described (a : h.Contact sc u) (R P₀ : Nat→Nat→Int) :
    ∃ rows : Nat→Five,∀ i, Source u h R P₀ (address h i) (rows i) := by
  have existsFor (l : Label) : ∃ row,Source u h R P₀ l row := by
    by_cases on : Live (reserve h.board) l
    · cases l with
      | inl x =>
        have live := on
        obtain ⟨k,m,w⟩ := on
        obtain ⟨y,f,s⟩ := shape a (a.vault.scope _ m _ w) (root (reserve h.board) x)
        exact ⟨_,.axis x y f live s⟩
      | inr k => exact ⟨_,.key k on⟩
    exact ⟨_,.omitSlot _ on⟩
  exact ⟨fun i=>Classical.choose (existsFor (address h i)),fun i=>
    Classical.choose_spec (existsFor (address h i))⟩

theorem Source.exact {l : Label} {row : Five} (s : Source u h R P₀ l row)
    (a : h.Contact sc u) (old : Old sc (grand u) h.ledger R P₀) :
    row.Valid (grand u) ∧
      Shadow sc (grand u) (selectedPrice (reserve h.board) l) row.word := by
  cases s with
  | omitSlot l off =>
    rw [selectedPrice,ite_eq_right off]
    refine ⟨fun _ _=>⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    have eq : zeroRow.word = fun _=>0 := by funext i;rfl
    rw [eq];exact Shadow.zero _ _
  | axis x y f live s =>
    rw [selectedPrice,ite_eq_left live]
    obtain ⟨k,m,w⟩ := live
    obtain ⟨c,on⟩ := root_info a.vault.top m w
    exact axisRow_exact a old (a.annotation.rosterOrder.mem_iff.mp c) on rfl s
  | key k m =>
    rw [selectedPrice,ite_eq_left (show Live (reserve h.board) (.inr k) from m)]
    obtain ⟨c,_⟩ := root_info a.vault.top m ((Docket.vault a.vault).both m).1
    exact keyRow_exact a old (a.annotation.rosterOrder.mem_iff.mp c)
      (a.annotation.rosterOrder.mem_iff.mp m) rfl

theorem source_ready (a : h.Contact sc u) (old : Old sc (grand u) h.ledger R P₀)
    {rows : Nat→Five} (s : ∀i<(pool h).length,Source u h R P₀ (address h i) (rows i)) :
    Prepared sc (grand u) h (fun i=>(rows i).word) :=
  ⟨fun i l=>Five.size ((s i l).exact a old).1,fun i l=>((s i l).exact a old).2⟩

#print axioms source_ready
#print axioms safe_old
#print axioms axisRow_exact
#print axioms keyRow_exact
end PortChart.Exit.Reopen.Gauge.Word
