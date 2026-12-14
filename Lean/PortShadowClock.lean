import PortShadowRestore
/-! Signed-price shadow movement from the physical directory and encoded
marks, irrespective of the exposed-height value on hidden endpoints. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

def SignedAt (x : Ctrl F P) (D : Nat) (a : Desk F P) (w : Books P) :=
  ∀i∈a.shelf.axes,key x (ptr D i)=w.p i
abbrev Signed (n R : Nat) (x : Ctrl F P) (a : Desk F P) (w : Books P) :=
  SignedAt x (base n R) a w

def charge := atStep 23 16 1 ;;ₚ block [.lit 12 10,.lit 13 12] ;;ₚ PortRefresh.twin false
def applyClock := ((swap ;;ₚ charge) ;;ₚ pulse) ;;ₚ swap

structure Frame (x y : Ctrl F P) (D N : Nat) : Prop where
  ix : ∀i,i<10 ∨ 36<i→y.index i=x.index i
  val : ∀i,i<12 ∨ 14≤i→i<D ∨ D+2*N≤i→y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

structure Charged (x y : Ctrl F P) (N T : Nat) : Prop where
  ix : ∀i,i<11 ∨ 13<i ∧ i≠23 → y.index i=x.index i
  val : ∀i,i<12 ∨ 14≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  addr : y.index 23=shadow T N
  amount : key y 12=key x 10

theorem chargeRun (sc : Scalars P) (u : Input F P) (p : Start N T A x) :
    ∃y,Runs sc u charge x y (4*N+13) ∧ Charged x y N T := by
  obtain ⟨v,c,e⟩ := atRun sc u x 23 16 1 (by decide) (by decide)
  let z := after sc v [.lit 12 10,.lit 13 12]
  have a : z.index 12=10 := rfl
  have b : z.index 13=12 := rfl
  obtain ⟨y,h,m⟩ := PortRefresh.twinRun sc u false a b (by omega)
  refine ⟨y,(c.seq ((straight sc u v [.lit 12 10,.lit 13 12]).seq h)).mono
    (by rw [p.size];change _+(2+_)≤_;omega),
    ?_,fun i s=>(m.vals i s).trans (congrFun e.val _),m.field.trans e.field,m.res.trans e.res,
    ?_,?_⟩
  · intro i s
    rw [m.keep _ (by omega) (by omega)]
    simp only [z,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),e.fix _ (by omega) (by omega)]
  · rw [m.keep _ (by decide) (by decide)]
    change v.index 23=_
    rw [e.sum,p.size,p.work]
    unfold PortScrub.workBase shadow;omega
  have h : key y 12=key v 10 := m.copy
  rw [h,key,e.val];rfl

theorem applyRun (sc : Scalars P) (u : Input F P) (p : Start N T A x) (lo : 49≤T)
    (dir : Directory T N x a.s) (tags₀ : Tagged T N x tag)
    (roles₀ : ∀i∈a.shelf.axes,x.index (roles T N+i)=code (a.s.g.role i))
    (size : ∀i∈a.shelf.axes,i<N)
    (prev : SignedAt x (shadow T N) a w) (pay : key x 10=δ) :
    ∃y,Runs sc u applyClock x y (54*N+28) ∧ Frame x y (shadow T N) N ∧
      SignedAt y (shadow T N) (a.bump δ) (w.tick a tag δ) := by
  obtain ⟨v,c,g⟩ := swapRun sc u p lo
  have ready := g.start p lo
  obtain ⟨z,r,b⟩ := chargeRun sc u ready
  have pt (j : Nat) (m : j<N) : 49≤z.index (slot T j) := by
    rw [b.ix _ (by unfold slot;omega),g.slotRead dir m lo]
    unfold owner;omega
  have dim := (b.ix 1 (by decide)).trans ready.size
  obtain ⟨z₁,e,f⟩ := pulseRun sc u dim ((b.ix _ (by decide)).trans ready.root)
    ((b.ix _ (by decide)).trans ready.roles) lo (by unfold shadow;omega) b.addr pt
  obtain ⟨y,k,d⟩ := swapRaw sc u ((f.same _ (by decide)).trans dim)
    ((f.same _ (by decide)).trans ((b.ix _ (by decide)).trans ready.owners))
    ((f.same _ (by decide)).trans ((b.ix _ (by decide)).trans ready.labels)) lo
  have hz (i : Nat) (s : 49≤i) : z₁.index i=v.index i :=
    (f.same _ (by omega)).trans (b.ix _ (by omega))
  refine ⟨y,(((c.seq r).seq e).seq k).mono (by omega),⟨?_,?_,
    d.field.trans (f.field.trans (b.field.trans g.field)),d.res.trans (f.res.trans (b.res.trans g.res))⟩,?_⟩
  · intro j h
    by_cases left : ∃i<N,j=owner T N i
    · obtain ⟨i,m,rfl⟩ := left
      rw [d.left i m,hz _ (by unfold donor tags;omega),g.right i m]
    by_cases right : ∃i<N,j=donor T N i
    · obtain ⟨i,m,rfl⟩ := right
      rw [d.right i m,hz _ (by unfold owner;omega),g.left i m]
    have neutral : ∀i<N,j≠owner T N i ∧ j≠donor T N i :=
      fun i e=>⟨fun c=>left ⟨i,e,c⟩,fun c=>right ⟨i,e,c⟩⟩
    rw [d.ix _ (by omega) neutral,f.same _ (by omega),b.ix _ (by omega),g.ix _ (by omega) neutral]
  · exact fun j h a=>(congrFun d.val j).trans ((f.val j a).trans
      ((b.val j h).trans (congrFun g.val j)))
  intro i h
  change i∈a.shelf.axes at h
  have m := size _ h
  have eq : rate z T N i=rate v T N i := by
    unfold rate word
    rw [b.ix (slot T i) (by unfold slot;omega),g.slotRead dir m lo,
      b.ix _ (by unfold owner;omega),b.ix _ (by unfold roles;omega)]
  have eq₁ : key y (ptr (shadow T N) i)=key z₁ (ptr (shadow T N) i) := by unfold key;rw [d.val]
  have eq₂ : key z (ptr (shadow T N) i)=key x (ptr (shadow T N) i) := by
    unfold key;rw [b.val _ (by unfold ptr shadow;omega),b.val _ (by unfold ptr shadow;omega),g.val]
  have eδ : key z 12=δ := by rw [b.amount,key,g.val];exact pay
  rw [eq₁,f.affects _ m,eq,eq₂,prev _ h,eδ,g.rateEq dir tags₀ m lo (roles₀ _ h)]
  rfl

#print axioms chargeRun
#print axioms applyRun

end PortShadow
