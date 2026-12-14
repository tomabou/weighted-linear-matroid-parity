import PortChartStamp

/-! Initialize the permanent manifest and first membership vector between the price pass and the four-register release. The persistent region is disjoint from both the queue cursor and a full 2N pair-label queue. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table} {price : Cmd} {C : Nat} {d : Bid} {B : List Nat}

def queueBase (t : Table) (u : Input F P) := flags t u.n+count u

theorem Job.queueRoom (D : Job F P) (ht : D.header=StencilPort.header t) :
    queueBase t D.u+2*D.N ≤ D.base := by
  have := D.cap
  unfold queueBase flags archive Job.base Job.N
  rw [ht]
  omega

structure Storage (t : Table) (u : Input F P) (d : Bid) (B : List Nat) (x : Ctrl F P) : Prop where
  manifest : Manifest t u d x
  status : Tagged t u B x

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Storage.move (s : Storage t u d B x)
    (keep : ∀ i, archive t u.n≤i → i<queueBase t u → y.index i=x.index i) :
    Storage t u d B y := by
  have q : queueBase t u=flags t u.n+count u := rfl
  have f : flags t u.n=archive t u.n+6 := rfl
  exact ⟨s.manifest.move (fun i hi l=>keep i hi (by omega)),
    s.status.move (fun j hj=>keep _ (by omega) (by omega))⟩

theorem Storage.release (s : Storage t D.u d B x) (sc : Scalars P) :
    Storage t D.u d B (after sc x releaseOps) := by
  have h := archiveMin t D.positive
  apply s.move
  intro i hi _
  simp only [releaseOps,after,act,key,ite_eq_right (show i≠0 by omega),ite_eq_right (show i≠1 by omega),
    ite_eq_right (show i≠9 by omega),ite_eq_right (show i≠21 by omega)]

structure Stock (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  placed : Placed t D x
  stored : Storage t D.u D.d (phase2 D.u D.d).B x

structure Seeded (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  fresh : Fresh t D x
  manifest : Manifest t D.u D.d x
  status : Tagged t D.u (phase2 D.u D.d).B x

theorem Stock.atPC (p : Stock t D x) (pc : Nat) : Stock t D (jump x pc) :=
  ⟨p.placed.atPC pc,p.stored.move (fun _ _ _=>rfl)⟩

theorem Stock.seeded (p : Stock t D x) (ht : D.header=StencilPort.header t)
    {y : RollCode.Tape F} (o : StencilInit.Output t D.u.n D.base (phase2 D.u D.d).M (tape x) y)
    (pc : Nat) : Seeded t D (RollCode.pack x y pc) := by
  have room : queueBase t D.u ≤ D.base := D.archived ht
  have s := p.stored.move (y:=RollCode.pack x y pc) (fun i lo hi=>o.free i
    (by rw [archiveDir] at lo;omega) (by omega))
  exact ⟨p.placed.fresh o pc,s.manifest,s.status⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem stockRun (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y, Runs sc u (boot t (price ;;ₚ stamp t)) x y ((C+2454)*(u.m*(64*u.n)*(64*u.n))) ∧
      Stock t (fromResume t h l e) y := by
  let D := fromResume t h l e
  obtain ⟨w,r,p⟩ := physical D
  obtain ⟨z,q,f,v,ix,s⟩ := pass p.price
  have low : MapRegs D z := p.price.regs.move (fun i hi=>ix _ (by omega))
  obtain ⟨y,a,k,m,b⟩ := stampRun t low
  have tags : Storage t D.u D.d (phase2 D.u D.d).B y := ⟨m,b⟩
  have placed : Placed t D (after D.sc y releaseOps) :=
    released p rfl rfl (k.field.trans f) (k.res.trans v)
      (fun i hi=>(k.keep i hi).trans (ix i hi)) (s.move k.val)
  refine ⟨_,(r.seq ((q.seq a).seq (straight D.sc D.u y releaseOps))).mono ?_,placed,
    tags.release D.sc⟩
  change 2390*(D.u.m*D.N*D.N)+(C*D.N^2+60*D.N+4)≤(C+2454)*(D.u.m*D.N*D.N)
  have n : D.N≤D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N D.legal.1
  have m' := Nat.mul_le_mul_right D.N n
  have cf := Nat.mul_le_mul_left C m'
  have sq := D.square
  have long := D.long
  rw [Nat.pow_two,Nat.add_mul C];omega

end PortChart
