import WordClock
/-! Separate every real debit into one uniform tick (possibly zero)
and a sparse replacement of the two newly-installed dummy prices.
All depth entries are unaffected by that replacement, even at a hot
release/reclosure. This holds on the raw address space, not just core. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open ParityShieldPort (depth)
open ParityProgressWitness (height)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s : Frontline F P} {w : Books P} {i j k d : Nat} {C δ : Lex P}

variable {v : Books P} {c : Cutout} {t : Nat}

def Mint (_s : Frontline F P) (w v : Books P) : Prop :=
  (∀ i,depthAt v i = depthAt w i) ∧
    (v.p=w.p ∨ ∃ (t d : Nat) (h : Lex P), ∀ i,v.p i=if i=t then -h else if i=d then h else w.p i)

theorem Mint.stay (s : Frontline F P) (w : Books P) : Mint s w w :=
  ⟨fun _=>rfl,.inl rfl⟩

theorem Mint.born (s : Frontline F P) (w : Books P) (A : Desk F P) (c : Cutout) (t d : Nat) :
    Mint s w (w.folder A c t d) := by
  have new : (w.folder A c t d).p=posted w A c t d := by
    unfold Books.folder
    cases h : A.s.before c <;> rfl
  constructor
  · intro i
    have eq := folderHeight A w c t d i
    change (w.folder A c t d).p i-depthAt (w.folder A c t d) i =
      posted w A c t d i-depthAt w i at eq
    rw [new] at eq
    grind
  right
  refine ⟨(A.tag c t d).tip,(A.tag c t d).bud,A.s.g.h (A.tag c t d).gate,?_⟩
  intro i
  rw [new]; rfl

theorem Mint.reply (s : Frontline F P) (w : Books P) (c : Cutout) (t d : Nat)
    (e : Desk.Response) : Mint s w (w.respond s.desk c t d e) := by
  cases e with
  | fuse => exact born _ _ _ _ _ _
  | swing | scrub => exact stay s w

theorem Mint.drop (zero : w.q k=0) (s : Frontline F P) (m : Mint s (Station.forgetKey w k) v) :
    Mint s w v :=
  ⟨fun i=>(m.1 i).trans (Station.eraseDepth zero i),m.2⟩

theorem Mint.edit (s : Frontline F P) (w : Books P) : Mint s w (w.next s) := by
  unfold Books.next
  cases s.desk.meet with
  | none => exact stay _ _
  | some p => exact reply _ _ _ _ _ _

def Flux (x y : Sheet F P) (b : Bill) (δ : Lex P) :=
  (b.ticks=0→δ=0) ∧ Mint x.line (shifted x.line x.book δ) y.book

theorem zeroTick (s : Frontline F P) (w : Books P) : shifted s w 0=w := by
  have z (i : Nat) : velocity s.desk s.mark 0 i=0 := by
    have q (r : Role) : move r (0:Lex P) 0=0 := by cases r <;> simp only [move] <;> grind
    unfold velocity
    split <;> simp [q]
  simp only [shifted,Books.tick,z]
  have h (v : Lex P) : v+0=v := by grind
  simp only [h]

theorem flux (p : Debit a D y E b) : ∃ δ, Flux x y b δ := by
  have same (δ : Lex P) (S : x.pre.line.desk.s=x.line.desk.s)
      (M : x.pre.line.mark=x.line.mark) :
      shifted x.line x.book δ=x.book.tick x.pre.line.desk x.pre.line.mark δ := by
    simp only [shifted,Books.tick,velocity,S,M]
  cases p.event with
  | edit _ _ => exact ⟨0,fun _=>rfl,by rw [zeroTick];exact Mint.edit _ _⟩
  | join _ _ _ _ => exact ⟨0,fun _=>rfl,by rw [zeroTick];exact Mint.reply _ _ _ _ _ _⟩
  | rise _ _ => exact ⟨0,fun _=>rfl,by rw [zeroTick];exact Mint.stay _ _⟩
  | @pulse δ _ trail _ _ =>
    obtain ⟨e,m,_⟩ := trail.structural
    exact ⟨δ,fun h=>by contradiction,by rw [same δ e m];exact Mint.stay _ _⟩
  | @release δ l q t d k E closed trail clean eq names evt cap old paid =>
    obtain ⟨e,m,_⟩ := trail.structural
    refine ⟨δ,fun h=>by contradiction,?_⟩
    rw [same δ e m]
    apply Mint.drop old.zero
    change Mint _ _ q.result.book
    cases hot : q.result.spent with
    | false =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,cold,_⟩ := old.split.detail
      rw [(cold hot).2.1];exact Mint.stay _ _
    | true =>
      unfold Finished at paid
      rw [ite_eq_left hot] at paid
      obtain ⟨pre,r,y,xs,app,tree,st,fr,bk,_⟩ := paid
      rw [bk];exact Mint.born _ _ _ _ _ _

#print axioms flux
end WordOrbit
