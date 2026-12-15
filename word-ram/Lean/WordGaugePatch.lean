import WordGaugeHigh
import WordGaugeMask
/-! Cut support and links evolve by erasing at most one key and then
prepending at most one gate. The fresh key is computed AFTER erasure:
if the old maximum is retired, its numeric slot may be reused immediately. -/
namespace WordOrbit.Stamp
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

structure Birth (F P : Type) where
  desk : Desk F P
  fork : Cutout
  tip : Nat
  bud : Nat
  root : Nat

def Birth.mask (g : Birth F P) := area g.desk g.fork g.tip
def Birth.link (g : Birth F P) := joint g.desk g.tip g.bud g.root

def rest (cs : List Nat) : Option Nat→List Nat
  | none=>cs
  | some k=>cs.erase k

theorem sub (cs : List Nat) (loss : Option Nat) : rest cs loss ⊆ cs := by
  cases loss
  · exact List.Subset.refl _
  exact fun _ m=>List.mem_of_mem_erase m

def next (xs : List Nat) (gate : Option (Birth F P)) : List Nat :=
  if gate.isSome then Desk.spare xs::xs else xs

def charge (gate : Option (Birth F P)) := gate.isSome.toNat

structure Patch (w W : Books P) (loss : Option Nat) (gate : Option (Birth F P)) : Prop where
  order : W.cs=next (rest w.cs loss) gate
  keep : ∀k∈rest w.cs loss, W.sets k=w.sets k ∧ W.link k=w.link k
  born : ∀g,gate=some g→
    W.sets (Desk.spare (rest w.cs loss))=g.mask ∧ W.link (Desk.spare (rest w.cs loss))=g.link

variable {g : Birth F P} {loss : Option Nat} {gate : Option (Birth F P)}

theorem idle (w : Books P) : Patch w w none (none : Option (Birth F P)) :=
  ⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩

def fresh (A : Desk F P) (c : Cutout) (t d : Nat) :=
  (A.s.before c).map (fun r=>Birth.mk A c t d r)

theorem latch (A : Desk F P) (c : Cutout) (t d : Nat)
    (pr : W.cs=rest w.cs loss) (ks : W.sets=w.sets) (ls : W.link=w.link) :
    Patch w (W.folder A c t d) loss (fresh A c t d) := by
  unfold Books.folder fresh
  cases s : A.s.before c with
  | none=>
    exact ⟨pr,fun _ _=>⟨congrFun ks _,congrFun ls _⟩,fun _ e=>nomatch e⟩
  | some r=>
    have free : Desk.spare W.cs∉W.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
    constructor
    · change Desk.spare W.cs::W.cs=Desk.spare _::_;rw [pr]
    · intro k m
      rw [←pr] at m
      have ok:=Books.atOld (z:=joint A t d r) (U:=area A c t)
        (p:=install W.p A.s.g.h (A.tag c t d)) free m
      exact ⟨ok.2.1.trans (congrFun ks _),ok.1.trans (congrFun ls _)⟩
    intro q e
    cases Option.some.inj e
    rw [←pr]
    exact ⟨ite_eq_left rfl,ite_eq_left rfl⟩

def created (s : Frontline F P) (i j t d : Nat) : Option (Birth F P) :=
  let c:=s.desk.indexedFork i j
  match s.desk.route s.mark c with
  | .fuse=>fresh s.desk c t d
  | _=>none

theorem join (s : Frontline F P) (w : Books P) (i j t d : Nat) :
    Patch w (w.fuse s i j t d) none (created s i j t d) := by
  unfold Books.fuse created;dsimp only
  cases s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse=>exact latch _ _ _ _ rfl rfl rfl
  | swing | scrub=>exact idle _

theorem paid (p : Debit a D y E b) :
    ∃ loss gate, Patch (F:=F) x.book y.book loss gate ∧ reward D+2*charge gate≤reward E := by
  have cost:=Address.charge p
  have inc : reward D≤reward E:=by omega
  have joins (i j t d : Nat) (hit : x.line.desk.meet=some (i,j))
      (pay : Priced x.line x.book (x.book.fuse x.line i j t d) D E) :
      ∃ loss gate, Patch (F:=F) x.book (x.book.fuse x.line i j t d) loss gate ∧
        reward D+2*charge gate≤reward E := by
    have g:=join x.line x.book i j t d
    refine ⟨_,_,g,?_⟩
    by_cases h : reward E<reward D+2
    · have q:=Address.tag pay hit h
      rw [g.order] at q
      cases e : created x.line i j t d with
      | none=>exact inc
      | some r=>
        rw [e] at q
        have eq:=congrArg List.length q
        change (Desk.spare x.book.cs::x.book.cs).length=x.book.cs.length at eq
        rw [List.length_cons] at eq;omega
    unfold charge;cases (created x.line i j t d).isSome <;> simp <;> omega
  cases p.event with
  | edit _ pay =>
    change ∃ loss gate,Patch (F:=F) x.book (x.book.next x.line) loss gate ∧ _
    unfold Books.next at pay ⊢
    cases m : x.line.desk.meet with
    | none=>exact ⟨_,_,idle _,inc⟩
    | some z=>rw [m] at pay;exact joins z.1 z.2 _ _ m pay
  | join hit _ _ pay=>exact joins _ _ _ _ hit pay
  | rise | pulse=>exact ⟨none,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,inc⟩
  | @release δ l q t d k E closed _ _ _ _ _ _ old pay=>
    change ∃ loss gate,Patch (F:=F) x.book q.result.book loss gate ∧ _
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
    cases spent : q.result.spent with
    | false=>
      rw [(cold spent).2.1]
      exact ⟨some k,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,inc⟩
    | true=>
      rw [(hot spent).2.2.2.2.1]
      refine ⟨some k,_,latch _ _ _ _ rfl rfl rfl,?_⟩
      unfold Finished at pay;rw [ite_eq_left spent] at pay
      obtain ⟨_,_,_,_,_,_,_,_,_,fee⟩:=pay
      unfold charge;generalize Option.isSome _ = e;cases e <;> simp <;> omega

#print axioms paid
end WordOrbit.Stamp
