import PortGrowthScatter
/-! Exact memory footprint of the simultaneous route and support stripe builder. -/
namespace PortGrowth
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit (Books Vault OpenPhase area)
open PortChart.Exit.Reopen (bud tip)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner Marked)
open PortSeat (Locator Locked Hooks Held Owns ownerIndex handle depot table freshMask freshStripe headMasks)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {c : Cutout} {w : Books P} {routes : Nat→List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

structure Stripe (x y : Ctrl F P) (T U B D S m n : Nat) : Prop where
  same : ∀j,j<10∨21<j→j<D∨D+n≤j→j<S∨S+n≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  routes : ∀j,j<n→y.index (D+j)=x.index (B+j)
  masks : ∀j,j<n→y.index (S+j)=peek x T U j m

structure Room (x : Ctrl F P) (N T U B D S : Nat) : Prop where
  label : 49≤T
  roster : 49≤U
  role : 49≤B
  last : T+6*N≤S
  edges : U+N≤S
  rate : B+N≤S
  sep : S+N≤D
  addr : ∀i,i<N→T+2*N≤x.index (slot T i) ∧ x.index (slot T i)<T+6*N

theorem Stripe.next (a : Stripe x y T U B D S m i) (r : Room x N T U B D S)
    (l : i<N) (f : Stroke y z (D+i) (S+i))
    (p : z.index (D+i)=y.index (B+i)) (q : z.index (S+i)=peek y T U i m) :
    Stripe x z T U B D S m (i+1) := by
  have h:=r.addr i l
  obtain ⟨lt,lu,lb,lt',lu',lb',sep,_⟩:=r
  refine ⟨fun j w b c=>(f.same j w (by omega) (by omega)).trans
    (a.same j w (by omega) (by omega)),f.field.trans a.field,f.val.trans a.val,
    f.res.trans a.res,?_,?_⟩
  · intro j k
    by_cases e : i=j
    · subst j;exact p.trans (a.same _ (by omega) (by omega) (by omega))
    exact (f.same _ (by omega) (by omega) (by omega)).trans (a.routes _ (by omega))
  intro j k
  by_cases e : i=j
  · subst j
    have t : y.index (slot T i)=x.index (slot T i):=
      a.same _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega)
    rw [q,peek,peek,t,a.same (U+i) (by omega) (by omega) (by omega),
      a.same (x.index (slot T i)) (by omega) (by omega) (by omega)]
  exact (f.same _ (by omega) (by omega) (by omega)).trans (a.masks _ (by omega))

def stripes := loop (.le 1 10) scatter
theorem stripesRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T U B D S m 0) (r : Room x N T U B D S) :
    ∃y,Runs sc u stripes x y (N*22+1) ∧ Stripe x y T U B D S m N := by
  let I (i : Nat) (v : Ctrl F P) := Beam v N T U B D S m i ∧ Stripe x v T U B D S m i
  have init : I 0 x:=⟨a,⟨fun _ _ _ _=>rfl,rfl,rfl,rfl,fun _ h=>by omega,fun _ h=>by omega⟩⟩
  have step (i) (l : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 10) ∧ ∃z,Runs sc u scatter y z 20 ∧ I (i+1) z := by
    have lt:=r.label
    have hi:=r.last
    have d:=r.sep
    have e:=r.addr _ l
    have h : y.index (slot T i)=x.index (slot T i):=
      g.2.same _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega)
    obtain ⟨z,w,f,t,p,q⟩:=scatterRun sc u g.1 r.roster r.role (by omega) (by omega) (by omega)
    refine ⟨?_,z,w,t,g.2.next r l f p q⟩
    rw [test,g.1.dim,g.1.count];omega
  have done (y) (s : I N y) : test y (.le 1 10) := by
    rw [test,s.1.dim,s.1.count];omega
  obtain ⟨y,k,_,e⟩:=iterate I init step done
  exact ⟨_,k,e⟩
#print axioms Stripe.next
#print axioms stripesRun

end PortGrowth
