import PortLaneColdSpace
import PortLaneScratchBound
import PortLaneRegCopy

/-! Fetch the real reserved arena end, restore all borrowed registers,
and reserve an N-word stack above the cursor allocator. -/
namespace PortLaneColdFloor
open Lean.Grind ParityCode ParityMachine PortChart
open PortFreshBank (top Space)
open TensorBlocks (Table)
open PortBill (physical)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

def pull : List Atom := [.inc 10,.get 87 10]
def fetch (t : Table) : Cmd :=
  block (PortLaneRegCopy.copy 10 112 12) ;;ₚ PortScanMeta.locate t ;;ₚ block pull ;;ₚ
    block (PortLaneRegCopy.copy 112 10 12) ;;ₚ block (PortLanePrefixSeal.paint 112 12)

def lower : List Atom := [.dec 87,.inc 86]
def trim : Cmd := block [.lit 86 0] ;;ₚ PortChart.loop (.le 1 86) (block lower)
def program (t : Table) := fetch t ;;ₚ trim

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {t : Table} {x : Ctrl F P} {R : Nat}

theorem fetchRun (wide : 128≤header t) (initial : Space t u x)
    (arena : PortScanArena.Arena t u R x)
    (guard : ∀ i, 112≤i → i<124 → x.index i=1) :
    ∃ y, Runs sc u (fetch t) x y (PortScanMeta.fee (physical u.n)+38) ∧
      y.index 87=PortScanArena.limit u.n R ∧ (∀ i, i≠87 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨a,lead,copy,saveFrame,af,av,ar⟩ :=
    PortLaneRegCopy.run (sc:=sc) (u:=u) 10 112 12 x (by decide)
  have k (i : Nat) (b : i<112 ∨ 124≤i) : a.index i=x.index i := saveFrame i b
  have q := PortFreshBank.before t u
  have mapped : Space t u a := by
    refine ⟨⟨?_,?_,initial.small,?_⟩,?_,?_,initial.even,initial.legal⟩
    · rw [k _ (by omega)];exact initial.dim
    · rw [k _ (by omega)];exact initial.pairs
    · rw [k _ (by omega)];exact initial.room
    · rw [k _ (by omega)];exact initial.rank
    · rw [k _ (by omega)];exact initial.high
  obtain ⟨b,locate,bkeep,cursor⟩ := PortScanMeta.locateRun sc mapped
  let c := after sc b pull
  have src : b.index 10+1=top t u+1 := congrArg (·+1) cursor
  have topHigh : 124≤top t u+1 := by
    have := PortScanArena.below t u
    omega
  have cptr : c.index 87=PortScanArena.limit u.n R := by
    simp [c,pull,after,act,setI,put,src,show top t u+1≠10 by omega]
    rw [bkeep.same _ (by omega),k _ (.inr topHigh),arena.last]
  have ckeep (i : Nat) (ten : i≠10) (no : i≠87) : c.index i=b.index i := by
    simp [c,pull,after,act,setI,put,ten,no]
  obtain ⟨d,restore,recover,restoreFrame,df,dv,dr⟩ :=
    PortLaneRegCopy.run (sc:=sc) (u:=u) 112 10 12 c (by decide)
  let y := after sc d (PortLanePrefixSeal.paint 112 12)
  have out (i : Nat) (b : i<112 ∨ 124≤i) : y.index i=d.index i :=
    (PortLanePrefixSeal.written (sc:=sc) 112 12 d i).trans (ite_eq_right (by omega))
  have obl (i : Nat) (b : 112≤i ∧ i<124) : y.index i=1 :=
    (PortLanePrefixSeal.written (sc:=sc) 112 12 d i).trans (ite_eq_left b)
  have restore87 : y.index 87=PortScanArena.limit u.n R := by
    rw [out _ (.inl (by decide)),restoreFrame _ (.inr (by decide)),cptr]
  have last : Runs sc u (block (PortLanePrefixSeal.paint 112 12)) d y 12 := by
    have h := straight sc u d (PortLanePrefixSeal.paint 112 12)
    rwa [PortLanePrefixSeal.lengths] at h
  have topTrace : Runs sc u (block pull) b c 2 := straight _ _ _ _
  refine ⟨y,?_,restore87,?_,?_,?_,?_⟩
  · unfold fetch
    exact (lead.seq (locate.seq (topTrace.seq (restore.seq last)))).mono (by omega)
  · intro i no
    by_cases inside : 112≤i ∧ i<124
    · exact (obl i inside).trans (guard i inside.1 inside.2).symm
    · rw [out i (by omega)]
      by_cases reg : 10≤i ∧ i<22
      · have z := recover (i-10) (List.mem_range.mpr (by omega))
        have e : 10+(i-10)=i := by omega
        rw [e,ckeep _ (by omega) (by omega),bkeep.same _ (by omega),copy (i-10) (by
          exact List.mem_range.mpr (by omega)),e] at z
        exact z
      · rw [restoreFrame i (by omega),ckeep i (by omega) no,bkeep.same _ (by omega),k i (by omega)]
  · exact rfl.trans (dv.trans (bkeep.val.trans av))
  · exact rfl.trans (df.trans (bkeep.field.trans af))
  · exact rfl.trans (dr.trans (bkeep.res.trans ar))

theorem trimRun {n H : Nat} (dim : x.index 1=n) (raw : x.index 87=H) (_fits : n≤H) :
    ∃ y, Runs sc u trim x y (4*n+2) ∧ y.index 87=H-n ∧
      (∀ i, i≠86 → i≠87 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let I (k : Nat) (y : Ctrl F P) :=
    y.index 86=k ∧ y.index 87=H-k ∧
    (∀ i, i≠86 → i≠87 → y.index i=x.index i) ∧
    y.value=x.value ∧ y.field=x.field ∧ y.result=x.result
  let start := after sc x [.lit 86 0]
  have init : I 0 start := by
    exact ⟨rfl,raw,fun i hi _ => by simp [start,after,act,setI,put,hi],rfl,rfl,rfl⟩
  have step (k : Nat) (lt : k<n) (y : Ctrl F P) (p : I k y) :
      ¬test y (.le 1 86) ∧ ∃ z, Runs sc u (block lower) y z 2 ∧ I (k+1) z := by
    obtain ⟨i,q,s,val,field,res⟩ := p
    have keep : y.index 1=n := (s 1 (by decide) (by decide)).trans dim
    let z := after sc y lower
    refine ⟨by simp [test,keep,i]; omega,z,straight _ _ _ _,⟨?_,?_,?_,val,field,res⟩⟩
    · simp [z,lower,after,act,setI,put,i]
    · simp [z,lower,after,act,setI,put,q] <;> omega
    · intro i b c
      exact (by simp [z,lower,after,act,setI,put,b,c] : z.index i=y.index i).trans (s i b c)
  have stop (y : Ctrl F P) (endState : I n y) : test y (.le 1 86) := by
    rcases endState with ⟨a,_,b,_,_,_⟩
    simp [test,a,(b 1 (by decide) (by decide)).trans dim]
  obtain ⟨y,trace,_,delta,stable,val,field,res⟩ :=
    PortChart.iterate (n:=n) (k:=2) I init step stop
  refine ⟨y,((straight sc u x [.lit 86 0]).seq trace).mono (by simp only [List.length_singleton]; omega),delta,stable,val,field,res⟩

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {price : Cmd} {z : Ctrl F P} {trees : PortRecordBank.Trees}
  {prior : PortRosterBootPC.Ready t price D x}

theorem initialise (cold : PortCold.Prepared prior z trees) (wide : 128≤header t)
    {L : Nat} (lbound : L≤2*D.N) :
    ∃ y, Runs D.sc D.u (program t) z y (PortScanMeta.fee D.N+4*D.N+40) ∧
      PortCold.Prepared prior y trees ∧
      y.index 87=PortScanArena.limit D.u.n (x.index 2)-D.N ∧
      y.index 60+L*(8*PortScanSort.levels D.N+4*PortScanSort.levels D.N)+
        (D.N*D.N)*(4*PortScanSort.levels D.N)+4*PortScanSort.levels D.N≤y.index 87 ∧
      y.index 87+2*PortScanSort.levels D.N≤PortScanArena.limit D.u.n (x.index 2) ∧
      (∀ i, i≠86 → i≠87 → y.index i=z.index i) ∧ y.value=z.value ∧ y.field=z.field ∧ y.result=z.result := by
  have dim : z.index 1=D.N := cold.chart.first.resident.buffer.live.factors.dim
  have posN : D.N=physical D.u.n := rfl
  obtain ⟨a,found,above,keep,av,af,ar⟩ := fetchRun (sc:=D.sc)
    wide cold.chart.first.loaded.space cold.arena (fun i lo hi => cold.markers i (by omega) (by omega))
  have alloc := PortLaneScratchBound.capacityRoom (R:=x.index 2) (L:=L) (Q:=D.N*D.N) D.positive
    (by simpa only [posN] using lbound) (by rw [←posN]; exact Nat.le_refl _)
  have enough : D.N≤PortScanArena.limit D.u.n (x.index 2) := by
    dsimp only at alloc
    rw [←posN] at alloc
    omega
  obtain ⟨y,trimmed,stack,fr,yv,yf,yr⟩ :=
    trimRun (sc:=D.sc) (u:=D.u) (x:=a) ((keep 1 (by decide)).trans dim) above enough
  have fixed (i : Nat) (hi : i≠86) (lo : i≠87) : y.index i=z.index i :=
    (fr i hi lo).trans (keep i lo)
  have pad : PortSeedPair.Padded prior y trees := cold.toPadded.paddedNext wide
    (fun i h => fixed i (by omega) (by omega)) (fixed 70 (by decide) (by decide))
    (fixed 80 (by decide) (by decide)) (fixed 82 (by decide) (by decide))
    (yv.trans av) (yf.trans af) (yr.trans ar)
  have base : y.index 60=PortScanArena.dynamic D.u.n (x.index 2) :=
    (fixed 60 (by decide) (by decide)).trans cold.floor
  refine ⟨y,?_,⟨pad,(fun i hl hu => (fixed i (by omega) (by omega)).trans (cold.markers i hl hu)),base⟩,
    stack,?_,?_,fixed,yv.trans av,yf.trans af,yr.trans ar⟩
  · unfold program
    exact ((found.seq trimmed)).mono (by rw [posN];omega)
  · rw [base,stack]
    simpa [PortScanArena.dynamic,←posN] using alloc.1
  · rw [stack]
    simpa [←posN] using alloc.2

#print axioms initialise
#print axioms fetchRun
end PortLaneColdFloor
