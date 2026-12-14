import PortEpochStripePrepend
import PortEpochStripeInit

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

def mount (k : Nat) := block [.mov 39 38,.mov 41 37,.mov 42 32] ;;ₚ
  many 39 (2*k) ;;ₚ hop 41 40 1 ;;ₚ hop 42 40 2

theorem mountRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (word : x.index 40=i) (small : i<physical u.n) :
    ∃y, Runs sc u (mount k) x y (9*physical u.n+13) ∧ Quiet x y ∧
      y.index 22=x.index 22 ∧ y.index 23=x.index 23 ∧
      Entry y (headAt u.n R k) i (bank u.n R+i) (ptr (queueBase t u) i) := by
  let x₀:=setI (setI (setI x 39 (x.index 38)) 41 (x.index 37)) 42 (x.index 32)
  let x₁:=setI x₀ 39 (x₀.index 39+2*k)
  have o : Runs sc u (block [.mov 39 38,.mov 41 37,.mov 42 32]) x x₀ 3:=straight sc u x _
  have q:=manyRun sc u x₀ 39 (2*k)
  have fixed : ∀j,j≠39→j≠41→j≠42→x₁.index j=x.index j:=by
    intro j l r s
    unfold x₁ x₀
    repeat rw [set_ne _ _ (by omega)]
  have point : x₁.index 39=headAt u.n R k:=by
    unfold x₁ x₀ headAt
    rw [set_eq,set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq,b.root]
  have lower : x₁.index 41=bank u.n R:=by
    unfold x₁ x₀;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq,b.role]
  have upper : x₁.index 42=queueBase t u:=by
    unfold x₁ x₀;rw [set_ne _ _ (by omega),set_eq,b.origin]
  have cur:=(fixed 40 (by decide) (by decide) (by decide)).trans word
  obtain ⟨v,r,val,field,res,l₁,a⟩:=shift sc u x₁ 41 40 1 (by decide) (by decide) (by decide)
  obtain ⟨y,s,val',field',res',l₂,e⟩:=shift sc u v 42 40 2 (by decide) (by decide) (by decide)
  have stable:∀j,j≠11→j≠39→j≠41→j≠42→y.index j=x.index j:=by
    intro j n l m p
    rw [e j p n,a j m n,fixed j l m p]
  have cur':=(a 40 (by decide) (by decide)).trans cur
  refine ⟨_,(o.seq (q.seq (r.seq s))).mono (by omega),
    ⟨fun j h=>stable j h.1 (by unfold safe at h;omega) (by unfold safe at h;omega)
      (by unfold safe at h;omega),field'.trans field,val'.trans val,res'.trans res⟩,
    stable _ (by decide) (by decide) (by decide) (by decide),
    stable _ (by decide) (by decide) (by decide) (by decide),
    ⟨(e _ (by decide) (by decide)).trans ((a _ (by decide) (by decide)).trans point),
      (e _ (by decide) (by decide)).trans cur',?_,?_⟩⟩
  · rw [e _ (by decide) (by decide),l₁,lower,cur,Nat.mul_one]
  rw [l₂,a _ (by decide) (by decide),upper,cur',ptr,Nat.mul_comm i 2]

def lodgeOne (k : Nat) := mount k ;;ₚ block lodge

theorem lodgeOneRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (s : Full t u R k xs x) (space : xs.length<physical u.n)
    (word : x.index 40=i) (small : i<physical u.n) :
    ∃ y,Runs sc u (lodgeOne k) x y (9*physical u.n+23) ∧
      Trail t u R k x y ∧ Full t u R k (i::xs) y ∧
      y.index 22=x.index 22 ∧ y.index 23=x.index 23 := by
  obtain ⟨v,r,q,beg,fin,entry⟩:=mountRun sc b bound word small
  have h:Trail t u R k x v:=q.trail b.pos b.floor
  obtain ⟨y,p,f,g,a,d⟩:=addRun sc (b.next h) bound (q.full b.pos b.floor bound s) space entry
  exact ⟨y,r.seq p,h.link f,g,a.trans beg,d.trans fin⟩

#print axioms lodgeOneRun
end PortStrips.Restart

