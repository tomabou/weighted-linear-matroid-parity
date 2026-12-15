import WordGaugeArchiveStep
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}
variable {xs ys : List Nat}


def oldE := Expr.load .gram (lit 16) (.reg .ti) (inc .inner)
def supportE := andE (readAt 3) (.load .gram (lit 4) (.reg .ti) (inc .inner))
def apexE := Expr.load .gram (lit 2) (.reg .ti) (lit 2)
def choices := andE (notE (eq (inc .inner) apexE))
  (andE (notE (eq (inc .inner) (.reg .tj))) (readAt 20))
def update := andE supportE (.test (.reg .tj) oldE choices)
def freshE := Expr.load .gram (lit 15) (.reg .ti) (inc .inner)
def updateVisible := iteE supportE freshE (readAt 20)
def cycleCmd := Cmd.both (.store .gram (lit 15) (.reg .ti) (inc .inner) update) (cell 20 updateVisible)
def archiveCmd := Cmd.loop .inner (.reg .terms) cycleCmd

def Visible (h : Mem b) (c : Cursor sc u) (xs : List Nat) (i : Nat) :=
  get h .gram 8 20 i=bit (light c xs i)
def Annotated (h : Mem b) (c : Cursor sc u) (j i : Nat) :=
  get h .gram 15 j (dir i)=bit (decide (i∈(after c).routes j))

structure Stationary (h : Mem b) (N : Nat) (c : Cursor sc u) (j : Nat) : Prop where
  live : Present h N (axes (after c))
  apex : get h .gram 2 j 2=dir (tip (after c).book j)
  mask : ∀i∈axes (after c),get h .gram 4 j (dir i)=bit ((after c).book.sets j i)
  before : ∀i∈axes (after c),get h .gram 16 j (dir i)=startAt c j i
  scope : ∀i,(after c).book.sets j i=true→i∈axes (after c)

theorem stationary (re : Reach T sc u (after c)) (p : prefixOK c xs j ys) (active : Present h N (axes (after c)))
    (idx : Flat.Index h (after c).book (axes (after c)) dir (N+1))
    (prior : Grid h 16 1 (baseBook c).cs.length (size c) (startAt c)) :
    Stationary h N c j := by
  have l:(after c).book.cs.length=(baseBook c).cs.length:=List.length_map _
  have hlt:j<(after c).book.cs.length:=l.symm ▸ p.2
  have apex:=idx.tipAt j hlt
  rw [Flat.key_dense _ hlt] at apex
  have r:=(WordRelative.Source.cycle c).1.restart
  have force:= (Compact.ready r).force
  refine ⟨active,apex,?_,?_,fun _ on=>force.scope _ (keyIn p) _ on⟩
  · intro i mi
    rw [idx.mask _ hlt _ mi,Flat.key_dense _ hlt]
    rfl
  intro i mi
  have index := Compact.Indexed.station re.authorized.1.state.mounted.st re.authorized.1.state.even
  have a:=index.all.length_eq
  rw [Compact.count,Compact.capacity] at a
  have e : i<size c := by
    unfold size
    rw [←l,a]
    exact WordOrbit.Packed.bound (WordOrbit.Packed.renew c) re.authorized.1 mi
  rw [dir,Nat.add_comm]
  exact prior j p.2 i e

theorem readCell (a : Const ρ) (hp : p≤33) (slot : atReg ρ .ti j) (idx : atReg ρ .inner i)
    (hi : Small b (dir i)) :
    Reads h ρ (.load .gram (lit p) (.reg .ti) (inc .inner)) (get h .gram p j (dir i)) := by
  refine .raw (.load (a.literal _ (by omega)) (var_read slot) (Ingest.Const.incAt a _ idx hi)) ?_
  revert p;decide

theorem region (p : Stationary h N c j) (a : Const ρ) (len : atReg ρ .terms N)
    (slot : atReg ρ .ti j) (idx : atReg ρ .inner i) (lt : i<N) :
    Reads h ρ supportE (bit ((after c).book.sets j i)) := by
  have r:=read8 a idx (h:=h) (p:=3) (by decide)
  rw [p.live i lt] at r
  split at r
  next mi=>
    have v:=readCell (h:=h) a (p:=4) (by decide) slot idx (len.small.down lt)
    rw [p.mask _ mi] at v
    exact r.no (by decide) v
  next off=>
    rw [Bool.eq_false_iff.mpr (fun on=>off (p.scope _ on))]
    exact r.yes .zero

theorem annotation (ord : prefixOK c xs j ys) (p : Stationary h N c j) (v : Visible h c xs i)
    (a : Const ρ) (len : atReg ρ .terms N) (slot : atReg ρ .ti j)
    (pick : atReg ρ .tj (winner c xs j)) (idx : atReg ρ .inner i) (lt : i<N) :
    Reads h ρ update (bit (decide (i∈(after c).routes j))) := by
  have si:=len.small.down lt
  apply (region p a len slot idx lt).ite
  · intro on
    cases e:finder c xs j with
    | none=>
      have miss:=readCell (h:=h) a (p:=16) (by decide) slot idx si
      rw [p.before i (p.scope _ on),oldExact _ (oldKey ord e) on] at miss
      have zero : atReg ρ .tj 0 := by simpa only [winner,e,Option.map_none,Option.getD_none,Int.natCast_zero] using pick
      exact (Reads.reg zero).yes miss
    | some r=>
      have nonzero:(winner c xs j:Int)≠0:=by simp [winner,e,dir];omega
      apply (Reads.reg pick).no nonzero
      have apex:Reads h ρ apexE (dir (tip (after c).book j)):=by
        rw [←p.apex]
        exact .raw (.load (a.literal _ (by decide)) (var_read slot) (a.literal _ (by decide))) (by decide)
      have cap:Small b (dir (tip (after c).book j)):=by
        have z:Fits b (dir (tip (after c).book j)):=by rw [←p.apex];exact Subtype.property _
        exact z
      have q:Reads h ρ (inc .inner) (dir i):=.raw (Ingest.Const.incAt a _ idx si) (by decide)
      have vi:=read8 (h:=h) a idx (p:=20) (by decide)
      rw [v] at vi
      have sel:=((Reads.equal a q apex si cap).neg a).conj
        (((Reads.equal a q (.reg pick) si pick.small).neg a).conj vi)
      have eq₀ : (!decide (dir i=dir (tip (after c).book j)) &&
          (!decide (dir i=winner c xs j) && light c xs i))=decide (i∈(after c).routes j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
          decide_eq_true_eq,picked ord on e,dir,Nat.add_right_cancel_iff]
        grind
      rw [←eq₀];exact sel
  intro off
  have no : i∉(after c).routes j:=fun s=>Bool.false_ne_true (off.symm.trans (rowExposure ord _ s))
  rw [decide_eq_false no];exact .zero

#print axioms annotation
end Archive

end Tint
end WordRAM.Native.Low32.Chrono
