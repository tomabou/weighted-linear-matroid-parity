import WordReleaseGrant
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
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}


open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat}
theorem closeFork (s : Const ρ) (len:atReg ρ .terms N) (vd:Double.Valid N g U) (m : tracks h 0 N (block g)) (a : Live h N g.desk.s) :
    ∃r z,Exec h ρ sealCmd z (21+29) ∧ Frame h r 8 0 ∧ Frame r z 8 4 ∧ Links z N g ∧
      Live z N g.desk.s := by
  have ss : Small b 8:=s.space.down (by decide)
  let r:=put h .gram 8 0 N (0:Nat)
  let z:=putKey r 0 N
  have fr : Frame h r 8 0:=Frame.id.put _ _
  have fz : Frame r z 8 4:=Frame.id.put _ _
  have ar:=shiftLive a fr ss
  have tr : tracks z 0 (N+1) (block g) := by
    intro i mi
    rw [fz.gr _ ss _ small_zero (.inr (by decide))]
    unfold r
    rw [read_put _ _ _ ss small_zero (len.small.down (by omega)) _ _ _ (nat_fits small_zero)]
    by_cases eq:i=N
    · have off:i∉g.desk.shelf.axes:=fun q=>by have:=vd.scope _ q;omega
      simp [block,eq] at off ⊢;simp [off]
    rw [ite_eq_right (by omega),m i (by omega)]
  obtain ⟨table,save⟩:=ar.toTable.write (k:=0) ss len.small
  have az : Live z N g.desk.s := by
    refine ⟨table,?_,a.room⟩
    intro i mi
    unfold parent z
    rw [save _ (a.room _ mi),ite_eq_right (by omega)];exact ar.valid i mi
  refine ⟨r,z,.both (.store (s.literal _ (by decide)) (s.literal _ (by decide)) (var_read len) .zero)
    (.store (s.literal _ (by decide)) (s.literal _ (by decide)) zero_read (var_read len)),fr,fz,⟨tr,?_⟩,az⟩
  intro i v
  rcases v with rfl|mi
  · have off:i∉g.desk.shelf.axes:=fun q=>Nat.lt_irrefl _ (vd.scope _ q)
    rw [block,ite_eq_right off,Double.point,ite_eq_left rfl]
    exact written ss (ss.down (by decide)) small_zero len.fit
  have mem:=vd.live _ mi
  rw [block,ite_eq_left mem,Double.point,ite_eq_right (Nat.ne_of_lt (vd.scope _ mem)),
    az.toTable.read (az.room _ mi)]
  exact congrArg Nat.cast (az.valid i mi)


def seedArms := Cmd.both (arm 5 .blk) (arm 6 .hit)
theorem armBits (a : Const ρ) (sz : Small b (N+1)) (v : Double.Valid N g U)
    (m : Links h N g) (x : atReg ρ .blk i) (y : atReg ρ .hit j)
    (tree : Fork U i j g.fork) (len : atReg ρ .terms N) :
    ∃r z,Exec h ρ seedArms z (bill 5 N+bill 6 N) ∧ Span h r 5 ∧ Span r z 6 ∧ Forest z N g := by
  have ss : Small b 8:=a.space.down (by decide)
  obtain ⟨r,f,t,l⟩:=buildArm a sz v (p:=5) (by decide) m x (ParitySenderTrack.finish tree.left) len
  obtain ⟨z,n,q,right⟩:=buildArm a sz v (p:=6) (by decide) (t.links ss (by decide) m) y
    (ParitySenderTrack.finish tree.right) len
  have rr:=(q.links ss (by decide) (t.links ss (by decide) m)).rows
  refine ⟨r,z,.both f n,t,q,fun i h=>rr i (by omega),?_⟩
  intro c mc live
  have eq:block g c=g.desk.s.g.block c+1:=ite_eq_left live
  have h₀ : Seen (block g) N (g.desk.s.g.block c+1):=⟨c,mc,eq⟩
  have fit : Fits b (g.desk.s.g.block c+1:Nat):=by rw [←eq,←rr c (by omega)];exact Subtype.property _
  rw [q.gr _ ss _ (ss.down (by decide)) (by decide),eq,l _ h₀ fit,right _ h₀ fit]
  refine ⟨by omega,by omega,?_⟩
  exact (not_congr Int.ofNat_inj).trans (WordOrbit.Stamp.Arm.apart tree)


namespace Dye
structure Guard (h out:Mem b):Prop where
  gr:∀p,Small b p→∀j,Small b j→(p≠8 ∨ j≠0 ∧ j≠2 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠16)→
    ∀i,get out .gram p j i=get h .gram p j i
  other:∀a,a≠.gram → out a=h a

theorem Guard.byFrame (m:Frame h out 8 t) (ok:t=0 ∨ t=2 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=16):Guard h out:=
  ⟨fun _ a _ b l=>m.gr _ a _ b (by omega),m.other⟩
theorem Guard.next (v:Guard h old) (m:Frame old out 8 t) (ok:t=0 ∨ t=2 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=16):Guard h out:=
  ⟨fun _ a _ b l i=>((byFrame m ok).gr _ a _ b l i).trans (v.gr _ a _ b l i),
    fun _ n=>(m.other _ n).trans (v.other _ n)⟩
theorem Guard.all (v:Guard h out) (sp:Small b p) (ne:p≠8) (i j:Nat):
    get out .gram p i j=get h .gram p i j:=by
  have sm:Small b (idx b i).val:=(idx b i).isLt
  have r:=v.gr p sp _ sm (.inl ne) j
  have eq:idx b (idx b i).val=idx b i:=Fin.ext (idx_eq sm)
  unfold get at r;rw [eq] at r;exact r

theorem Guard.span (v:Guard h old) (m:Span old out t) (ok:t=5 ∨ t=6):Guard h out:=
  ⟨fun _ a _ b l i=>(m.gr _ a _ b (by omega) i).trans (v.gr _ a _ b l i),
    fun _ n=>(m.other _ n).trans (v.other _ n)⟩

def prepare:=Cmd.both sealCmd seedArms

theorem forest (s:Const ρ) (sz:Small b (N+1)) (len:atReg ρ .terms N)
    (a:atReg ρ .blk i) (c:atReg ρ .hit j) (v:Double.Valid N g U) (tree:Fork U i j g.fork)
    (m:tracks h 0 N (block g)) (live:Live h N g.desk.s):
    ∃z,Exec h ρ prepare z (500*N+116) ∧ Guard h z ∧ Forest z N g ∧ Live z N g.desk.s:=by
  obtain ⟨r,z,stamp,f,t,links,e⟩:=closeFork s len v m live
  obtain ⟨l,o,run,p,q,rows⟩:=armBits s sz v links a c tree len
  have cost:500*N+116=21+29+(bill 5 N+bill 6 N):=by
    have:=Double.charge (N:=N)
    unfold Double.time at this;omega
  rw [cost]
  have ss:=s.space.down (show 8≤66 by decide)
  have eq:∀i,get o .gram 8 4 i=get z .gram 8 4 i:=fun i=>
    (q.gr _ ss _ (ss.down (by decide)) (by decide) _).trans
      (p.gr _ ss _ (ss.down (by decide)) (by decide) _)
  refine ⟨_,.both stamp run,(((Guard.byFrame f (by decide)).next t (by decide)).span p (by decide)).span q
    (by decide),rows,⟨fun k sk=>by rw [eq];exact e.toTable k sk,?_,e.room⟩⟩
  intro i mi;unfold parent key;rw [eq];exact e.valid i mi

#print axioms forest
end Dye
end Relay
end WordRAM.Native.Low32.Chrono
