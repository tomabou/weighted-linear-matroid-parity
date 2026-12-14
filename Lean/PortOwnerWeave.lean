import PortOwnerPeel
/-! Recover the old roster, role, live owner, cap winner and vault addresses using bounded machine arithmetic. The release arm registers remain live throughout. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

open PortGauge.Trim.Yard.Files (zeroCell)
open PortScanArena (mark)
open PortChart.Exit.Reopen (tip bud)

def kept (i : Nat) := i<10 ∨ 30≤i ∧ i≤35 ∨ 48<i
structure Still (x y : Ctrl F P) : Prop where
  same : ∀i,kept i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Still.join (e : Still x y) (f : Still y z) : Still x z:=
  ⟨fun i h=>(f.same i h).trans (e.same i h),f.field.trans e.field,f.val.trans e.val,f.res.trans e.res⟩

def start (t : Table) := (PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ block [.mov 21 12]
def aim := ((runUp 10 36 1 256 ;;ₚ runUp 12 36 1 280) ;;ₚ runUp 39 36 1 297) ;;ₚ runUp 40 39 1 1
def unroll (t : Table) := start t ;;ₚ aim

structure Land (x : Ctrl F P) (R A N : Nat) : Prop where
  dim : x.index 1=N
  arena : x.index 36=R
  rd : x.index 21=A

structure Aim (x : Ctrl F P) (T U R A N : Nat) : Prop where
  dim : x.index 1=N
  mark : x.index 10=T
  side : x.index 12=U
  old : x.index 21=A
  cell : x.index 39=zeroCell R N
  root : x.index 40=rootCell R N

theorem startRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (start t) x y (165*physical u.n+64) ∧
      Still x y ∧ Land y R (extent t u) (physical u.n):=by
  obtain ⟨v,c,f,r,k⟩ := PortRole.recoverRun sc sp
  have high := PortScanArena.below t u
  have wide := StencilPivotWindow.ceiling t
  have layout : PortRoster.Layout t u v := by
    refine ⟨(k _ (by omega) (by omega)).trans sp.dim,
      (k _ (by omega) (by omega)).trans sp.pairs,sp.small,?_⟩
    rw [k _ (by omega) (by omega)]
    exact sp.room
  obtain ⟨w,e,m,l⟩ := PortRoster.prepRun sc layout
  have a := (m.same 1 (by decide)).trans ((f.same 1 (by decide)).trans dim)
  have b := (m.same 36 (by decide)).trans (r.trans ar.first)
  have p : w.index 12=extent t u := by simpa using l.memory
  let y:=setI w 21 (w.index 12)
  have q : Runs sc u (block [.mov 21 12]) w y 1:=straight sc u w _
  refine ⟨y,((c.seq e).seq q).mono ?_,⟨?_,m.field.trans f.field,m.val.trans f.val,m.res.trans f.res⟩,
    a,b,(set_eq _ _ _).trans p⟩
  · unfold PortScanMeta.fee physical;omega
  intro i l
  unfold kept at l
  rw [show y.index i=w.index i from set_ne _ _ (by omega),m.same _ (by omega)]
  rcases l with h|h
  · exact f.same _ (.inl h)
  exact k _ (by omega) (by omega)

theorem aimRun (sc : Scalars P) (u : Input F P) (p : Land x R A N) :
    ∃y,Runs sc u aim x y (846*N+12) ∧ Still x y ∧ Aim y (R+256*N) (R+280*N) R A N:=by
  obtain ⟨a,f,ah⟩:=runUpRun sc u x 10 36 1 256 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨b,g,bh⟩:=runUpRun sc u a 12 36 1 280 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨c,h,ch⟩:=runUpRun sc u b 39 36 1 297 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y,r,yh⟩:=runUpRun sc u c 40 39 1 1 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  have an:=(ah.kept 1 (by decide) (by decide)).trans p.dim
  have bn:=(bh.kept 1 (by decide) (by decide)).trans an
  have cn:=(ch.kept 1 (by decide) (by decide)).trans bn
  rw [p.dim] at f ah
  rw [an] at g bh
  rw [bn] at h ch
  rw [cn] at r yh
  have v:= (ah.kept 36 (by decide) (by decide)).trans p.arena
  have w:= (bh.kept 36 (by decide) (by decide)).trans v
  have stay (i : Nat) (l : kept i ∨ i=21) : y.index i=x.index i:=by
    unfold kept at l
    rw [yh.kept _ (by omega) (by omega),ch.kept _ (by omega) (by omega),
      bh.kept _ (by omega) (by omega),ah.kept _ (by omega) (by omega)]
  refine ⟨y,(((f.seq g).seq h).seq r).mono (by omega),⟨fun i a=>stay i (.inl a),
    yh.field.trans (ch.field.trans (bh.field.trans ah.field)),
    yh.val.trans (ch.val.trans (bh.val.trans ah.val)),
    yh.res.trans (ch.res.trans (bh.res.trans ah.res))⟩,
    ⟨(yh.kept _ (by decide) (by decide)).trans cn,?_,?_,
      (stay _ (.inr rfl)).trans p.rd,?_,?_⟩⟩
  · rw [yh.kept _ (by decide) (by decide),ch.kept _ (by decide) (by decide),
      bh.kept _ (by decide) (by decide),ah.out,p.arena,Nat.mul_comm N 256]
  · rw [yh.kept _ (by decide) (by decide),ch.kept _ (by decide) (by decide),
      bh.out,v,Nat.mul_comm N 280]
  · rw [yh.kept _ (by decide) (by decide),ch.out,w,zeroCell,Nat.mul_comm N 297]
  rw [yh.out,ch.out,w,rootCell];omega

theorem unrollRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (unroll t) x y (1011*physical u.n+76) ∧ Still x y ∧
      Aim y (mark u.n R) (PortRole.bank u.n R) R (extent t u) (physical u.n):=by
  obtain ⟨v,f,c,p⟩:=startRun sc sp ar dim
  obtain ⟨y,r,k,z⟩:=aimRun sc u p
  exact ⟨y,(f.seq r).mono (by omega),c.join k,z⟩

#print axioms unrollRun

end Redirect

end Arm

end PortOwnerView

/-! Decode the falling gate descriptor using the physical winner pointer, then choose the opposite endpoint from its recorded tip. No order on logical cut identifiers is used. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

open PortGauge.Trim.Yard.Files (zeroCell)
open PortChart.Exit.Reopen (bud tip)
def fetch:=block [.get 39 39,.get 15 40,.inc 40,.inc 40,.get 14 40]
def card:=block [.get 41 39,.inc 39,.get 42 39,.inc 39,.inc 39,.get 13 39]
def choose:=equal 34 41 (block [.mov 25 42]) (block [.mov 25 41])
def gather:=(fetch ;;ₚ card) ;;ₚ choose
def aside (i : Nat):=i≠13 ∧ i≠14 ∧ i≠15 ∧ i≠25 ∧ i≠39 ∧ i≠40 ∧ i≠41 ∧ i≠42

structure Taken (x y : Ctrl F P) (V N M i D : Nat) : Prop where
  mask : y.index 13=M
  deck : y.index 14=atlas V N
  root : y.index 15=V
  bud : y.index 25=D
  first : y.index 41=i
  keep : ∀j,aside j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Posted (x : Ctrl F P) (R V N S M : Nat) (w : Books P) (k : Nat) : Prop where
  ticket : x.index (zeroCell R N)=S
  base : x.index (rootCell R N)=V
  floor : x.index (index R N)=atlas V N
  first : x.index S=(w.link k).1
  second : x.index (S+1)=(w.link k).2
  address : x.index (S+3)=M
  tip : x.index 34=tip w k

theorem Posted.hold (q : Posted x R V N S M w k) (a : Still x y) (n : 64≤N)
    (s : 49≤S) : Posted y R V N S M w k :=
  ⟨(a.same _ (by unfold kept zeroCell;omega)).trans q.ticket,
   (a.same _ (by unfold kept rootCell;omega)).trans q.base,
   (a.same _ (by unfold kept index;omega)).trans q.floor,
   (a.same _ (by unfold kept;omega)).trans q.first,
   (a.same _ (by unfold kept;omega)).trans q.second,
   (a.same _ (by unfold kept;omega)).trans q.address,
   (a.same _ (by unfold kept;decide)).trans q.tip⟩

theorem chooseRun (sc : Scalars P) (u : Input F P) (a:x.index 34=tip w k)
    (b:x.index 41=(w.link k).1) (c:x.index 42=(w.link k).2) :
    Runs sc u choose x (setI x 25 (bud w k)) 4:=by
  by_cases e:x.index 34=x.index 41
  · have l : x.index 42=bud w k:=by
      rw [c,bud]
      rw [a,b,tip] at e
      split <;> split at e <;> simp_all
    have r : Runs sc u (block [.mov 25 42]) x (setI x 25 (bud w k)) 1:=by
      rw [←l];exact straight sc u x _
    exact (Runs.eq e r _).mono (by decide)
  have l : x.index 41=bud w k:=by
    rw [b,bud]
    rw [a,b,tip] at e
    split <;> split at e <;> simp_all
  have r : Runs sc u (block [.mov 25 41]) x (setI x 25 (bud w k)) 1:=by
    rw [←l];exact straight sc u x _
  exact (Runs.ne e r _).mono (by decide)

theorem gatherRun (sc : Scalars P) (u : Input F P) (e : Aim x T U R A N)
    (p : Posted x R V N S M w k) (n : 64≤N) (s : 49≤S):
    ∃y,Runs sc u gather x y 15 ∧ Taken x y V N M (w.link k).1 (bud w k):=by
  let b:=after sc x [.get 39 39,.get 15 40,.inc 40,.inc 40,.get 14 40]
  have a : Runs sc u fetch x b 5:=straight sc u x _
  have one : b.index 39=S:=by simp [b,after,act,setI,put,e.cell,p.ticket]
  have two : b.index 15=V:=by
    have m : rootCell R N≠39:=by unfold rootCell;omega
    simp [b,after,act,setI,put,e.root,m,p.base]
  have three : b.index 14=atlas V N:=by
    have addr: rootCell R N+1+1=index R N:=rfl
    have m : 49≤index R N:=by unfold index;omega
    simp [b,after,act,setI,put,e.root,addr,show index R N≠39 by omega,show index R N≠15 by omega,
      show index R N≠40 by omega,p.floor]
  have hi (j : Nat) (lo : 49≤j) : b.index j=x.index j:=by
    simp [b,after,act,setI,put,show j≠39 by omega,show j≠15 by omega,show j≠40 by omega,show j≠14 by omega]
  have a₁:=(hi S s).trans p.first
  have a₂:=(hi (S+1) (by omega)).trans p.second
  have a₃:=(hi (S+3) (by omega)).trans p.address
  let c:=after sc b [.get 41 39,.inc 39,.get 42 39,.inc 39,.inc 39,.get 13 39]
  have r : Runs sc u card b c 6:=straight sc u b _
  have f : c.index 41=(w.link k).1:=by simp [c,after,act,setI,put,one,a₁]
  have g : c.index 42=(w.link k).2:=by
    simp [c,after,act,setI,put,one,show S+1≠39 by omega,show S+1≠41 by omega,a₂]
  have m : c.index 13=M:=by
    simp [c,after,act,setI,put,one,show S+3≠39 by omega,show S+3≠41 by omega,show S+3≠42 by omega,a₃]
  have z:=chooseRun sc u (show c.index 34=tip w k from p.tip) f g
  refine ⟨_,(a.seq r).seq z,m,three,two,set_eq _ _ _,f,?_,rfl,rfl,rfl⟩
  intro i kep
  obtain ⟨a,b₀,d,e,q,r₀,s₀,t₀⟩:=kep
  rw [set_ne _ _ e]
  simp [c,b,after,act,setI,put,a,b₀,d,q,r₀,s₀,t₀]

#print axioms gatherRun

end Redirect

end Arm

end PortOwnerView

/-! Finish setting up the predecessor cursor and fetch the direct-child row from the atlas. No dormant previous pointer participates in this initialization. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

open PortChart.Exit.Reopen (tip bud)
open PortGauge.Trim.Yard.Files (zeroCell)
open PortScanArena (mark)

def plot := ((runUp 14 14 41 1 ;;ₚ runUp 15 15 1 13) ;;ₚ runUp 23 10 25 2) ;;ₚ runUp 24 10 35 2
def regs := block [.get 14 14,.lit 16 0,.lit 17 1,.lit 18 0,.mov 19 10,.mov 20 12]
def begin (t : Table) := ((unroll t ;;ₚ gather) ;;ₚ plot) ;;ₚ regs

structure Dots (x : Ctrl F P) (T U R A V N M i D p : Nat) : Prop where
  dim : x.index 1=N
  mark : x.index 10=T
  side : x.index 12=U
  old : x.index 21=A
  mask : x.index 13=M
  deck : x.index 14=atlas V N+i
  head : x.index 15=V+13*N
  source : x.index 23=slot T D
  target : x.index 24=slot T p

theorem plotRun (sc : Scalars P) (u : Input F P) {p : Nat}
    (a : Aim z T U R A N) (b : Taken z x V N M i D)
    (h : z.index 35=p) (hi : i<N) (hd : D<N) (hp : p<N) :
    ∃y,Runs sc u plot x y (30*N+12) ∧ Still x y ∧ Dots y T U R A V N M i D p:=by
  obtain ⟨y1,r1,h1⟩:=runUpRun sc u x 14 14 41 1 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y2,r2,h2⟩:=runUpRun sc u y1 15 15 1 13 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y3,r3,h3⟩:=runUpRun sc u y2 23 10 25 2 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y4,r4,h4⟩:=runUpRun sc u y3 24 10 35 2 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  have dn : x.index 1=N:=(b.keep _ (by unfold aside;decide)).trans a.dim
  have dt : x.index 10=T:=(b.keep _ (by unfold aside;decide)).trans a.mark
  have y₁ : y1.index 1=N:=by rw [h1.kept 1 (by decide) (by decide),dn]
  have y₂ : y2.index 25=D:=by rw [h2.kept 25 (by decide) (by decide),h1.kept 25 (by decide) (by decide),b.bud]
  have y₃ : y3.index 35=p:=by rw [h3.kept 35 (by decide) (by decide),h2.kept 35 (by decide) (by decide),h1.kept 35 (by decide) (by decide),b.keep _ (by unfold aside;decide),h]
  rw [b.first] at r1 h1
  rw [y₁] at r2 h2
  rw [y₂] at r3 h3
  rw [y₃] at r4 h4
  have stay (j : Nat) (l : kept j ∨ j=10 ∨ j=12 ∨ j=13 ∨ j=21) : y4.index j=x.index j:=by
    unfold kept at l
    rw [h4.kept _ (by omega) (by omega),h3.kept _ (by omega) (by omega),
      h2.kept _ (by omega) (by omega),h1.kept _ (by omega) (by omega)]
  have dm : y3.index 10=T:=by rw [h3.kept 10 (by decide) (by decide),h2.kept 10 (by decide) (by decide),h1.kept 10 (by decide) (by decide),dt]
  refine ⟨y4,(((r1.seq r2).seq r3).seq r4).mono (by omega),⟨fun j l=>stay j (.inl l),
      h4.field.trans (h3.field.trans (h2.field.trans h1.field)),
      h4.val.trans (h3.val.trans (h2.val.trans h1.val)),
      h4.res.trans (h3.res.trans (h2.res.trans h1.res))⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [stay _ (by unfold kept;decide),dn]
  · rw [stay _ (by unfold kept;decide),dt]
  · rw [stay _ (by unfold kept;decide),b.keep _ (by unfold aside;decide),a.side]
  · rw [stay _ (by unfold kept;decide),b.keep _ (by unfold aside;decide),a.old]
  · rw [stay _ (by unfold kept;decide),b.mask]
  · rw [h4.kept 14 (by decide) (by decide),h3.kept 14 (by decide) (by decide),h2.kept 14 (by decide) (by decide),h1.out,b.deck,Nat.mul_one]
  · rw [h4.kept 15 (by decide) (by decide),h3.kept 15 (by decide) (by decide),h2.out,h1.kept 15 (by decide) (by decide),b.root,Nat.mul_comm N 13]
  · rw [h4.kept 23 (by decide) (by decide),h3.out,h2.kept 10 (by decide) (by decide),h1.kept 10 (by decide) (by decide),dt,slot,Nat.mul_comm D 2]
  rw [h4.out,dm,slot,Nat.mul_comm p 2]

theorem regsRun (sc : Scalars P) (u : Input F P) {p : Nat}
    (a : Dots x T U R A V N M i D p) (m : x.index (atlas V N+i)=C) :
    ∃y,Runs sc u regs x y 6 ∧ Still x y ∧ Fixed y T U M C (V+13*N) N ∧
      Info y T U A (slot T D) (slot T p) N 0 := by
  let y:=after sc x [.get 14 14,.lit 16 0,.lit 17 1,.lit 18 0,.mov 19 10,.mov 20 12]
  have stay (j : Nat) (k : kept j) : y.index j=x.index j:=by
    unfold kept at k
    simp [y,after,act,setI,put,show j≠14 by omega,show j≠16 by omega,show j≠17 by omega,
      show j≠18 by omega,show j≠19 by omega,show j≠20 by omega]
  refine ⟨y,straight sc u x _,⟨stay,rfl,rfl,rfl⟩,
    ⟨a.dim,a.mark,a.side,a.mask,?_,a.head,rfl,rfl⟩,
    ⟨a.dim,rfl,rfl,rfl,?_,?_,?_,a.source,a.target⟩⟩
  · simp [y,after,act,setI,put,a.deck,m]
  · simp [y,after,act,setI,put,a.mark,slot]
  · simp [y,after,act,setI,put,a.side]
  simpa only [Nat.add_zero] using (show y.index 21=A from a.old)

theorem beginRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (p : Posted x R V (physical u.n) S M w k) (f : Base x (physical u.n) R V)
    (n : 64≤physical u.n) (s : 49≤S) (large : 49≤V)
    (hi : (w.link k).1<physical u.n) (hd : bud w k<physical u.n)
    (hp : x.index 35<physical u.n) :
    ∃y,Runs sc u (begin t) x y (1041*physical u.n+109) ∧
      Still x y ∧ Fixed y (mark u.n R) (PortRole.bank u.n R) M
        (layer V (physical u.n) (w.link k).1) (V+13*physical u.n) (physical u.n) ∧
      Info y (mark u.n R) (PortRole.bank u.n R) (extent t u)
        (slot (mark u.n R) (bud w k)) (slot (mark u.n R) (x.index 35)) (physical u.n) 0 := by
  obtain ⟨z,a,b,c⟩:=unrollRun sc sp ar dim
  obtain ⟨v,g,h⟩:=gatherRun sc u c (p.hold b n s) n s
  have j : Still z v:=⟨fun l k=>h.keep l (by unfold kept at k;unfold aside;omega),h.field,h.val,h.res⟩
  obtain ⟨w₁,o,d₁,d₂⟩:=plotRun sc u c h (b.same _ (by unfold kept;decide)) hi hd hp
  have m : Still x w₁:=(b.join j).join d₁
  have v₀ := (m.same (atlas V (physical u.n)+(w.link k).1) (by unfold atlas kept;omega)).trans (f.rows _ hi)
  obtain ⟨y,r,y₁,y₂,y₃⟩:=regsRun sc u d₂ v₀
  exact ⟨y,(((a.seq g).seq o).seq r).mono (by omega),m.join y₁,y₂,y₃⟩

#print axioms beginRun

end Redirect

end Arm

end PortOwnerView

/-! Late alias directory and normalized role tags after clearing and opening. Dormant prev/gate values require no semantic interpretation. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page
variable {s : Book P}
def aliasAt (a : Page P) (b : Nat→Nat) (i : Nat) : Nat :=
  if a.live i then unpack i (a.row i) else b i

def previous (a : Page P) (b : Nat→Option Nat) (j : Nat) : Option Nat :=
  if 2*j∈a.ids then (a.result (2*j)).elim (b j) (fun p=>some p.1) else b j

def gateway (a : Page P) (b : Nat→Nat) (j : Nat) : Nat :=
  if 2*j∈a.ids then inlet (a.result (2*j)) (b j) else b j

theorem Receipt.directory (e : Receipt job x y job.ids) (v : Valid job)
    (d₀ : Directory job.T job.N x s) (a : Desk F P) :
    Directory job.T job.N y
      (written a (job.aliasAt s.g.block) (job.previous s.prev) (job.gateway s.gate)).s :=by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi
    change job.aliasAt s.g.block i<job.N
    unfold aliasAt
    split
    next live=>
      have us:=(job.on.mp (v.own i hi live).1).1
      unfold unit at us
      omega
    exact d₀.slots.bounded _ hi
  · intro i hi
    change y.index (PortArm.slot job.T i)=owner job.T job.N (job.aliasAt s.g.block i)
    rw [e.slot i hi,aliasAt]
    by_cases live : job.live i
    · rw [ite_eq_left ⟨live,(v.own i hi live).1⟩,ite_eq_left live,cell,unit,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [ite_eq_right (fun t=>live t.1),ite_eq_right live,d₀.slots.addr _ hi]
  · exact fun i hi=>(e.name i hi).trans (d₀.slots.name _ hi)
  · intro i hi
    change y.index (owner job.T job.N i+1)=pointer job.T (job.previous s.prev i)
    rw [e.link i hi,d₀.links.prev _ hi,previous]
    split
    · cases job.result (2*i) <;>rfl
    rfl
  · intro i hi
    change y.index (owner job.T job.N i+2)=job.gateway s.gate i
    rw [e.gate i hi,d₀.links.gate _ hi,gateway]
  exact fun i hi=>(e.index i hi).trans (d₀.links.name _ hi)

theorem Receipt.words (e : Receipt job x y job.ids) (v : Valid job) (j : Nat) (hj:j<job.N):
    y.index (job.U+j) = if job.live j then job.ink j else x.index (job.U+j) :=by
  rw [e.role j hj]
  by_cases live : job.live j
  · rw [ite_eq_left live,ite_eq_left ⟨live,(v.own j hj live).1⟩]
  rw [ite_eq_right live,ite_eq_right (fun h=>live h.1)]

theorem codeEq (m : Option Nat) : PortRoster.Stem.encode m = PortOwnerView.code m:=by
  cases m with
  | none=>rfl
  | some i=> change i+1=1+i;omega

def emitTag (a : Page P) (f : Nat→Option Nat) (gone j : Nat) :=
  if 2*j∈a.ids then a.row (2*j) else if j=gone then 0 else PortOwnerView.code (f j)

theorem Receipt.tags (e : Receipt job x y job.ids) (v : Valid job)
    (q : Redirect.Cleared z x job.T job.N k)
    (d₀ : Tagged job.T job.N z ds) (j : Nat) (hj:j<job.N) :
    y.index (bank job.T job.N+j)=job.emitTag ds k j:=by
  have lo:=v.room.low
  rw [e.tag _ hj,emitTag]
  by_cases h : 2*j∈job.ids
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  by_cases yes:j=k
  · rw [ite_eq_left yes,yes,q.off]
  rw [ite_eq_right yes,q.keep _ (by unfold stable bank;omega) (by omega),d₀ j hj,codeEq]

#print axioms Receipt.directory
#print axioms Receipt.tags
end Page

end Arm

end PortOwnerView

/-! Connect the live predecessor pass, the single old-tag deletion, and the exact billed owner sweep with a fixed physical program. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page
open Redirect (Room Applied Cleared)
theorem InputAt.carried (p : Valid job) (v : InputAt job x)
    (keep : ∀l,l≤17 ∧ l≠11 ∨ 30≤l ∧ l≤35 ∨ job.U+job.N≤l →y.index l=x.index l) : InputAt job y:=by
  have high (l : Nat) (up : job.U+job.N≤l) := keep l (.inr (.inr up))
  have large:=p.high
  refine ⟨v.fixed.move (fun _ l no=>keep _ (by omega)),⟨(keep _ (by omega)).trans v.stated.left,
    (keep _ (by omega)).trans v.stated.right,(keep _ (by omega)).trans v.stated.stem,
    (keep _ (by omega)).trans v.stated.gate,(keep _ (by omega)).trans v.stated.tip,
    (keep _ (by omega)).trans v.stated.mate,
    v.stated.source.copy (fun l sl _=>high l (by omega))⟩,?_,?_,?_⟩
  · intro i hi
    exact (high _ (by have :=p.room.mask;omega)).trans (v.marks i hi)
  · intro i hi
    exact (high _ (by have :=p.room.row;omega)).trans (v.rows i hi)
  intro j hj
  dsimp only
  have eq : stripe y (job.row j) job.M job.H (job.base j)=
      stripe x (job.row j) job.M job.H (job.base j):=by
    rw [stripe,stripe,high _ (by have :=p.room.hooks;omega)]
  rw [eq]
  obtain ⟨l,b⟩:=v.ink _ hj
  exact ⟨l,fun _ hn=>(high _ (by omega)).trans (b _ hn)⟩


def press := (Redirect.scan ;;ₚ Redirect.launch) ;;ₚ scan
def price (a : Page P) := 59*a.N+20+a.ticket*a.ids.length

structure Enter (a : Page P) (x : Ctrl F P) (D A : Nat) (d : Desk F P) : Prop where
  page : InputAt a x
  addr : Redirect.Info x a.T a.U A (slot a.T D) (slot a.T a.tail) a.N 0
  dark : D<a.N
  room : Room a.T a.U A a.N
  dir : Directory a.T a.N x d.s

structure Updates (a : Page P) (x y : Ctrl F P) (D A : Nat) (d : Desk F P) : Prop where
  trace : ∃b c,
    Applied x b a.T a.U A (slot a.T D) (slot a.T a.tail) 0 a.N ∧
    Cleared b c a.T a.N (d.s.g.block D) ∧ Receipt a c y a.ids

theorem pressRun (sc : Scalars P) (u : Input F P) (p : Valid job) (e : Enter job x D A d) :
    ∃y,Runs sc u press x y job.price ∧ Updates job x y D A d:=by
  obtain ⟨b,f,q⟩:=Redirect.scanRun sc u job.N e.addr e.room e.dir.slots (by omega)
  have lo:=p.room.low
  have slotHigh:=p.room.slots
  have small:=e.dir.slots.bounded _ e.dark
  have k₁ (l : Nat) (hl : l≤25) (on : Redirect.safe l) : b.index l=x.index l:=
    q.keep e.dir.slots _ on (by intro j _;unfold owner;omega)
  have landing:=(q.directory e.dir lo)
  have fixed : Fixed b job.T job.U job.M job.C job.H job.N :=
    e.page.fixed.move (fun _ _ _=>k₁ _ (by omega) (by unfold Redirect.safe;omega))
  obtain ⟨c,g,m⟩:=Redirect.seekTagRun sc u ((k₁ 23 (by decide) (by unfold Redirect.safe;decide)).trans e.addr.old)
    (landing.slots.addr D e.dark) (landing.links.name _ small) lo small fixed.dim fixed.slot
  obtain ⟨v,h,t,s⟩:=Redirect.clearRun (job:=job) sc u m fixed lo
  change Cleared b v job.T job.N (d.s.g.block D) at t
  have page : InputAt job v:=by
    refine InputAt.carried p e.page ?_
    intro i ok
    rw [t.keep _ (by unfold stable;omega) (by unfold bank;omega)]
    apply q.keep e.dir.slots _ (by unfold Redirect.safe;omega)
    intro l ll
    unfold owner
    omega
  obtain ⟨y,o,l⟩:=surveyRun sc u p page s
  exact ⟨y,((f.seq (g.seq h)).seq o).mono (by unfold price;omega),⟨b,v,q,t,l⟩⟩

def reserved (a : Page P) (l : Nat) := Redirect.kept l ∧
  (l<a.T ∨ a.T+6*a.N≤l) ∧ (l<a.T+8*a.N ∨ a.T+9*a.N≤l) ∧ (l<a.U ∨ a.U+a.N≤l)

structure Finishes (a : Page P) (x y : Ctrl F P) : Prop where
  keep : ∀l,a.reserved l→y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Updates.ends (p : Valid job) (e : Enter job x D A d) (q : Updates job x y D A d):
    Finishes job x y :=by
  obtain ⟨b,c,v,t,g⟩:=q.trace
  have lo:=p.room.low
  have high:=p.room.slots
  have small:=e.dir.slots.bounded _ e.dark
  refine ⟨?_,g.field.trans (t.field.trans v.field),
    g.val.trans (t.val.trans v.val),g.res.trans (t.res.trans v.res)⟩
  intro i h
  unfold reserved Redirect.kept at h
  rw [g.keep _ (by unfold retained stable;omega),t.keep _ (by unfold stable;omega) (by unfold bank;omega)]
  exact v.keep e.dir.slots _ (by unfold Redirect.safe;omega) (fun j hj=>by unfold owner;omega)

#print axioms pressRun
#print axioms Updates.ends
end Page

end Arm

end PortOwnerView

/-! Read back the actual owner map, active predecessor word, gate, tag and role from the post-disclosure tape, with exact memory preservation. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page
def labels (a : Page P) (d : Desk F P) : Nat→Nat:=a.aliasAt d.s.g.block
noncomputable def links (a : Page P) (x : Ctrl F P) (A D : Nat) (d : Desk F P) :=
  a.previous (Redirect.routed x a.T a.U A a.N D a.tail d.s.prev)
def doors (a : Page P) (d : Desk F P) := a.gateway d.s.gate
noncomputable def output (a : Page P) (x : Ctrl F P) (A D : Nat) (d v : Desk F P) :=
  written v (a.labels d) (a.links x A D d) (a.doors d)

structure Reads (a : Page P) (x y : Ctrl F P) (A D : Nat) (d : Desk F P)
    (ds : Nat→Option Nat) : Prop extends Finishes a x y where
  dir : ∀v,Directory a.T a.N y (a.output x A D d v).s
  tag : ∀i,i<a.N→y.index (bank a.T a.N+i)=a.emitTag ds (d.s.g.block D) i
  hue : ∀i,i<a.N→y.index (a.U+i)=if a.live i then a.ink i else x.index (a.U+i)

theorem Updates.read (p : Valid job) (e : Enter job x D A d)
    (tag : Tagged job.T job.N x ds) (q : Updates job x y D A d) :
    Reads job x y A D d ds := by
  have frame := q.ends p e
  obtain ⟨b,c,v,t,g⟩:=q.trace
  have lo:=p.room.low
  have high:=p.room.slots
  have small:=e.dir.slots.bounded _ e.dark
  have after:=v.directory e.dir lo
  refine ⟨frame,?_,?_,?_⟩
  · intro d₁
    apply g.directory p (s:={d.s with prev:=Redirect.routed x job.T job.U A job.N D job.tail d.s.prev})
    exact after.copy (fun l ll h=> t.keep _ (by unfold stable;omega) (by unfold bank;unfold PortArm.limit at h;omega))
  · apply g.tags p t
    intro i hi
    rw [v.keep e.dir.slots _ (by unfold Redirect.safe bank;omega) (fun _ _=>by unfold owner bank;omega)]
    exact tag i hi
  intro i hi
  rw [g.words p _ hi,t.keep _ (by unfold stable;omega) (by unfold bank;omega),
    v.keep e.dir.slots _ (by unfold Redirect.safe;omega) (fun _ _=>by unfold owner;omega)]

theorem beginLink {x₀ : Ctrl F P} (e : Redirect.Still x₀ x) (p : Valid job) (low : 49≤A)
    (_d₀ : Directory job.T job.N x₀ d.s) (i : Nat) :
    job.links x A D d i=job.links x₀ A D d i:=by
  have lo:=p.room.low
  have high:=p.room.slots
  have tr (l : Nat) : Redirect.Reach x job.T job.U A 0 job.N l ↔
      Redirect.Reach x₀ job.T job.U A 0 job.N l:=by
    unfold Redirect.Reach Redirect.lit
    apply exists_congr
    intro j
    rw [e.same (A+j) (by unfold Redirect.kept;omega),
      e.same (job.U+j) (by unfold Redirect.kept;omega),
      e.same (slot job.T j) (by unfold Redirect.kept slot;omega)]
  have eq : Redirect.routed x job.T job.U A job.N D job.tail d.s.prev =
      Redirect.routed x₀ job.T job.U A job.N D job.tail d.s.prev :=by
    funext j
    unfold Redirect.routed
    by_cases h : Redirect.Reach x job.T job.U A 0 job.N (owner job.T job.N j+1)
    · rw [ite_eq_left h,ite_eq_left ((tr _).mp h)]
    rw [ite_eq_right h,ite_eq_right (mt (tr _).mpr h)]
  rw [links,links,eq]

theorem Reads.join {x₀ : Ctrl F P} (p : Valid job) (q : Reads job x y A D d ds)
    (e : Redirect.Still x₀ x) (low : 49≤A) (d₀ : Directory job.T job.N x₀ d.s):
    Reads job x₀ y A D d ds:=by
  have lo:=p.room.low
  have high:=p.room.slots
  refine ⟨⟨fun i h=>(q.keep _ h).trans (e.same _ h.1),q.field.trans e.field,
    q.val.trans e.val,q.res.trans e.res⟩,?_,q.tag,?_⟩
  · intro v
    have eq:=funext (beginLink (D:=D) e p low d₀)
    rw [output,←eq];exact q.dir v
  intro i m
  rw [q.hue i m,e.same _ (by unfold Redirect.kept;omega)]

#print axioms Updates.read
#print axioms Reads.join
end Page

end Arm

end PortOwnerView

