import PortLaunchAttach
import PortTracked
import BoardCalendar

/-! Install the verified physical decoder after the slot-tracked, stamped
preamble. Its scratch discipline preserves the published manifest,
every basis flag, the queue capacity and the terminal output list. -/
namespace PortLaunch.Tracking
open Lean.Grind ParityCode ParityRectRun PortChart PortTracked PortPrefix
open TensorBlocks (Table)
open RollKernel (Recipe)
open PortController (step join)
open PortRoute (Route)
open PortChart.PriceBank (program)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}

def insert (t : Table) (price : Cmd) (rest : Program) := lead t (debit t price) ++ rest
def targetPC (t : Table) (price : Cmd) := entryPC t (debit t price)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y : Ctrl F P} {t : Table} {u : Input F P}

structure Resumed (t : Table) (price : Cmd) (D : Job F P) (z : Ctrl F P) : Prop where
  raw : Opened t (debit t price) D z
  archive : PortRelease.Archive t D.u D.d (PortPivot.phase2 D.u D.d).B z
  queue : queueBase t D.u + 2*D.N ≤ z.index (StencilPort.header t+1)
  empty : z.result=[]
  tracks : Tracks t D.u (initialLabels D.u (PortPivot.phase2 D.u D.d).B) z
  space : PortChart.extent t D.u ≤ z.index (StencilPort.header t+1)

theorem decodedSeed (h : Start t price D x) :
    ∃ z, Runs D.sc D.u (decoder t) x z (640*D.u.n) ∧
      Resumed t price D (jump z (targetPC t price)) := by
  obtain ⟨y,r,d⟩ := decodeRun h.state.fresh
  have low := decoderLow r
  let z := jump y (targetPC t price)
  have f : Low x z := ⟨low.ix,low.field,low.value,low.result⟩
  have := StencilQuiet.low t
  refine ⟨y,r,⟨opened (price:=debit t price) (y:=z) rfl (d.jump _),
    f.archive h.archive,?_,f.result.trans h.empty,?_,?_⟩⟩
  · exact Nat.le_trans h.queue (Nat.le_of_eq (f.ix _ (by omega)).symm)
  · have := archiveMin t D.positive
    exact h.tracks.move
      (fun _ _ => f.ix _ (by unfold flags;omega))
      (fun _ _ => f.ix _ (by unfold positions queueBase flags;omega))
  · exact Nat.le_trans h.space (Nat.le_of_eq (f.ix _ (by omega)).symm)

theorem resumeCombined (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (h : Start a.tab price D x) :
    ∃ z i, Segment (step (body a price reject ret (insert a.tab price rest) gap tail)
        D.sc D.u) x z i ∧ i ≤ 640*D.u.n ∧ Resumed a.tab price D z := by
  let p := debit a.tab price
  let m := insert a.tab price rest
  obtain ⟨suffix,e⟩ := located a p reject ret rest (back a price reject ret m gap tail)
  let pre := PortController.program (readyBody a.tab p)
  have len : pre.length = addr (readyBody a.tab p) := by
    unfold pre
    rw [progEq,List.length_append];rfl
  have low : jump x pre.length = x := by rw [len]; unfold p; rw [←h.state.pc];rfl
  obtain ⟨y,g,data⟩ := decodedSeed h
  obtain ⟨i,lim,r⟩ := g pre suffix
  rw [low,len] at r
  have prog : PortController.program (body a price reject ret m gap tail) =
      pre ++ lead a.tab p ++ suffix := by
    change PortController.program (PortWeighted.body a p reject ret
      (lead a.tab p ++ rest) (back a price reject ret m gap tail)) = _
    rw [e,progEq]
    unfold pre
    rw [progEq (readyBody a.tab p)]
    simp only [List.append_assoc]
  refine ⟨_,i,?_,lim,data⟩
  rw [step,prog]
  exact r

def delivered (t : Table) (price : Cmd) (D : Job F P) (v : Book F P) (z : Ctrl F P) :=
  Resumed t price D z ∧ v = nextLog t D z

theorem firstRoute (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (cap : 64 ≤ c) (deg : Nat) (h : Start a.tab price D x) :
    Certified D.u.m D.u.n (initialLog D) ∧ ∃ v, size (initialLog D) < size v ∧
      Route a ret (front a price reject (insert a.tab price rest))
        (back a price reject ret (insert a.tab price rest) gap tail) D.sc D.u c deg
        (initialLog D) v (diff (spent D.u.n v) (spent D.u.n (initialLog D))) x
        (delivered a.tab price D v) := by
  obtain ⟨z,i,r,lim,b⟩ := resumeCombined a reject ret rest gap tail h
  obtain ⟨ok,ex,st⟩ := b.raw.log
  exact ⟨h.state.saved,_,st,.single ok ex (.host rfl rfl r
    (Nat.le_trans (show i ≤ 4096*D.u.n by omega) (PortOuterDebit.pay (snapshot a.tab D z)
      (PortPivot.phase2 D.u D.d).M D.positive cap deg (PortDispatchLedger.kernel a D.u.n))) ⟨b,rfl⟩)⟩

theorem seededRoute (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (cap : 64 ≤ c) (deg : Nat)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m) :
    ∃ (D : Job F P) (x : Ctrl F P) (i : Nat), D.u=u ∧ D.sc=sc ∧
      Segment (step (body a program reject ret (insert a.tab program rest) gap tail) sc u)
        u.start x i ∧ i ≤ preambleCost 4 u.m u.n ∧ Start a.tab program D x ∧
      Certified u.m u.n (initialLog D) ∧ ∃ v, size (initialLog D) < size v ∧
      Route a ret (front a program reject (insert a.tab program rest))
        (back a program reject ret (insert a.tab program rest) gap tail) sc u c deg
        (initialLog D) v (diff (spent u.n v) (spent u.n (initialLog D))) x
        (delivered a.tab program D v) := by
  obtain ⟨suffix,p⟩ := first a program reject ret (insert a.tab program rest) gap tail
  obtain ⟨_,h,x,j,r,lim,pc,b⟩ :=
    fullTracked a.tab program 4 suffix sc legal even large PriceBank.uniform
  unfold debit at p
  rw [←p] at r
  let D := fromResume a.tab h legal even
  have q : Start a.tab program D x := start rfl pc b
  exact ⟨D,x,j,rfl,rfl,r,lim,q,firstRoute a reject ret rest gap tail cap deg q⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem asSample (t : Table) (D : Job F P) (z : Ctrl F P) :
    nextLog t D z = PortOuterDebit.put (initialLog D)
      ((BoardCalendar.init (desk D.u D.sc t z)).snapshot none) := rfl

#print axioms decodedSeed
#print axioms resumeCombined
#print axioms firstRoute
#print axioms seededRoute
#print axioms asSample

end PortLaunch.Tracking
