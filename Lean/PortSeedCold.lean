import PortSeedPass

/-! Build the actual lane winner tree and every descriptor using the
same physical binary scale as the receiver banks. All winners are null
until the first (separate) threshold/extraction pass. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordArena (Zone)
open PortDeadlineWalk (words)
open PortRecordScale (Source width zone)
set_option maxHeartbeats 1200000

def fixed (i : Nat) := i<58 ∨ 97≤i

structure Cache (g : Zone) (z : Ctrl F P) : Prop where
  sep : g.Separated
  empty : ∀ i∈g.heap.cells, z.index i=0
  jobs : ∀ j<g.size-1, words z (g.D+4*j)=PortDeadlineTable.job g.D g.R j

structure Preset (g : Zone) (z : Ctrl F P) : Prop extends Cache g z where
  lane : z.index 70=g.Q
  start : z.index 71=g.leaf
  desc : z.index 72=g.desc

def cold := PortDeadlineTable.program ;;ₚ PortDeadlineClear.program
def init := PortRecordScale.preload 27 28 ;;ₚ cold

variable {F P : Type} {x y z : Ctrl F P} {n R i j k : Nat} {g : Zone} {xs : List Nat}

theorem Cache.next (h : Cache g x) (f : ∀ j,100≤j → j<g.Q → y.index j=x.index j) :
    Cache g y := by
  obtain ⟨lo,d,q,_⟩ := h.sep.levels
  refine ⟨h.sep,fun i m=>?_,?_⟩
  · obtain ⟨_,_,a,b⟩ := h.sep.bounds i m
    exact (f _ a (by omega)).trans (h.empty i m)
  intro j m
  have span := h.sep.descriptors
  unfold Zone.keys PortRecordRoute.keysAfter at span
  change j<2^(g.d+1)-1 at m
  have e := h.jobs j m
  unfold words at e ⊢
  rw [f _ (by omega) (by omega),f _ (by omega) (by omega),
    f _ (by omega) (by omega),f _ (by omega) (by omega)]
  exact e

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : Input F P}

theorem coldRun (a : g.Prepared x) :
    ∃ y, Runs sc u cold x y ((40*(2^g.d-1)+19)+(4*g.extent+1)) ∧
      Frame x y g.R g.Q fixed ∧ Preset g y := by
  obtain ⟨lo,up,klo,khi⟩ := a.sep.levels
  obtain ⟨v,r,jobs,vkeep,vval,vfield,vres,reg,stable⟩ :=
    PortDeadlineTable.runComplete (sc:=sc) (u:=u) a.table (by omega)
  have init : v.index 86=g.R := (reg 86 (by decide) (by decide)).trans a.start
  have stop : v.index 87=g.R+g.extent := (reg 87 (by decide) (by decide)).trans a.stop
  obtain ⟨y,q,e⟩ := PortDeadlineClear.run (sc:=sc) (u:=u) (n:=g.extent)
    (by rw [init];omega) ((reg _ (by decide) (by decide)).trans a.zero)
    (by rw [stop,init])
  have wins := a.sep.winners
  have free := a.sep.descriptors
  rw [Zone.finishAddr] at free
  have keep (i) (m : i≠86) (h : i<g.R ∨ g.D≤i) : y.index i=v.index i := by
    rw [e.protect i m,init,stop,ite_eq_right (by omega)]
  have reg' (i) (l : 70≤i) (u : i<86) : y.index i=x.index i :=
    (keep i (by omega) (by omega)).trans (reg i l (by omega))
  refine ⟨y,r.seq q,⟨?_,e.value.trans vval,e.field.trans vfield,e.result.trans vres⟩,
    ⟨a.sep,?_,?_⟩,(reg' 70 (by decide) (by decide)).trans a.key,
    (reg' 71 (by decide) (by decide)).trans a.leaf,
    (reg' 72 (by decide) (by decide)).trans a.desc⟩
  · intro i l h
    unfold fixed at l
    apply Eq.trans (keep i (by omega) (by omega))
    by_cases k : i<60
    · exact stable _ k
    by_cases j : i<100
    · exact reg i (by omega) j
    exact vkeep i (by omega) (by omega)
  · intro i m
    obtain ⟨b,c,_,_⟩ := a.sep.bounds i m
    rw [e.protect i (by omega),init,stop,ite_eq_left (by omega)]
  intro j m
  rw [Zone.parents] at m
  have job := jobs j m
  unfold words at job ⊢
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),
    keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact job

theorem initRun (a : Source x n 27 28 xs) :
    ∃ y, Runs sc u init x y (120*width n+56) ∧
      Frame x y (zone n x).R (zone n x).Q fixed ∧ Preset (zone n x) y := by
  obtain ⟨z,r,b,j,_⟩ := PortRecordScale.launch (sc:=sc) (u:=u) a
  obtain ⟨y,q,c,v⟩ := coldRun (sc:=sc) (u:=u) j.toPrepared
  refine ⟨y,(r.seq q).mono ?_,⟨fun i m o => (c.keep _ m o).trans
    (b.keep _ (by unfold fixed at m;omega)),c.val.trans b.value,c.field.trans b.field,
    c.res.trans b.result⟩,v⟩
  rw [PortRecordScale.costSpan]
  change 64*width n+36+(40*(width n-1)+19+(4*(4*width n-1)+1))≤_
  omega

#print axioms Cache.next
#print axioms coldRun
#print axioms initRun

end PortSeedPair
