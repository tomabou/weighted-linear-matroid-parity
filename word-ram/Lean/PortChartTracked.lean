import PortChartSlots
import PortChartSeeded

/-! Load stable physical slots for every even endpoint and carry them through release and startup. Neither the initial side nor an endpoint ID is supplied by an oracle. -/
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
variable {D : Job F P} {t : Table} {price : Cmd} {C : Nat}

structure Tracked (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  seeded : Seeded t D x
  points : Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) x

structure SlotStock (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  held : Stock t D x
  points : Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) x

theorem SlotStock.atPC (p : SlotStock t D x) (pc : Nat) : SlotStock t D (jump x pc) :=
  ⟨p.held.atPC pc,p.points.move (fun _ _=>rfl) (fun _ _=>rfl)⟩

theorem SlotStock.tracked (p : SlotStock t D x) (ht : D.header=StencilPort.header t)
    {y : RollCode.Tape F} (o : StencilInit.Output t D.u.n D.base (phase2 D.u D.d).M (tape x) y)
    (pc : Nat) : Tracked t D (RollCode.pack x y pc) := by
  have room := D.extentRoom ht
  have a : archive t D.u.n≤flags t D.u.n := by unfold flags;omega
  have b : flags t D.u.n≤positions t D.u := by unfold positions queueBase;omega
  unfold extent at room
  refine ⟨p.held.seeded ht o pc,p.points.move ?_ ?_⟩
  · intro i hi
    apply o.free
    · rw [archiveDir] at a
      omega
    · omega
  · intro i hi
    apply o.free
    · rw [archiveDir] at a
      omega
    · omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem slotStockRun (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y, Runs sc u (boot t ((price ;;ₚ stamp t) ;;ₚ slots t)) x y ((C+2455)*(u.m*(64*u.n)*(64*u.n))) ∧
      SlotStock t (fromResume t h l e) y := by
  let D := fromResume t h l e
  obtain ⟨w,r,p⟩ := physical D
  obtain ⟨z,q,f,v,ix,s⟩ := pass p.price
  have low : MapRegs D z := p.price.regs.move (fun i hi=>ix _ (by omega))
  obtain ⟨y,a,k,m,b⟩ := stampRun t low
  have tags : Storage t D.u D.d (phase2 D.u D.d).B y := ⟨m,b⟩
  obtain ⟨y',a',k',m',pts⟩ := slotsRun t (low.move (fun i hi=>k.keep _ (by omega))) tags
  have tags' : Storage t D.u D.d (phase2 D.u D.d).B y' :=
    ⟨m',pts.tags (Identifies.initial _ _)⟩
  have u' := k.trans k'
  have placed : Placed t D (after D.sc y' releaseOps) :=
    released p rfl rfl (u'.field.trans f) (u'.res.trans v)
      (fun i hi=>(u'.keep i hi).trans (ix i hi)) (s.move u'.val)
  refine ⟨_,(r.seq (((q.seq a).seq a').seq (straight D.sc D.u y' releaseOps))).mono ?_,
    ⟨placed,tags'.release D.sc⟩,?_⟩
  · change 2390*(D.u.m*D.N*D.N)+(C*D.N^2+60*D.N+64*D.N+4)≤(C+2455)*(D.u.m*D.N*D.N)
    have n : D.N≤D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N D.legal.1
    have o := Nat.mul_le_mul_right D.N n
    have cf := Nat.mul_le_mul_left C o
    have sq := D.square
    have long := D.long
    have ge : 64≤D.N := by have := D.positive;unfold Job.N;omega
    have ge' := Nat.mul_le_mul_right D.N ge
    rw [Nat.pow_two,Nat.add_mul C];omega
  · have base := archiveMin t D.positive
    have high : ∀ i, archive t D.u.n≤i → (after D.sc y' releaseOps).index i=y'.index i := by
      intro i hi
      simp only [releaseOps,after,act,key,ite_eq_right (show i≠0 by omega),ite_eq_right (show i≠1 by omega),
        ite_eq_right (show i≠9 by omega),ite_eq_right (show i≠21 by omega)]
    exact pts.move (fun j _=>high _ (by unfold flags;omega))
      (fun j _=>high _ (by unfold positions queueBase flags;omega))

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem trackedSegment (t : Table) (price : Cmd) (back : Program)
    (p : SlotStock t D x) (ht : D.header=StencilPort.header t) (pc : x.pc=addr (frontBody t price)) :
    ∃ y k, Segment (PortController.step (readyBody t price ++ back) D.sc D.u) x y k ∧
      k≤StencilStartup.fee D.u.n ∧ y.pc=addr (readyBody t price) ∧ Tracked t D y := by
  let front := PortController.program (frontBody t price)
  have len : front.length=addr (frontBody t price) := by
    unfold front
    rw [progEq,List.length_append];rfl
  obtain ⟨y,k,r,b,g⟩ := StencilInit.segment p.held.placed.chart D.sc D.u x front back
  have e : RollCode.pack x (tape x) front.length=x := by rw [len,←pc];rfl
  rw [e,len] at r
  have prog : PortController.program (readyBody t price ++ back) =
      front ++ StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t price)) ++ back := by
    rw [readyBody,progEq]
    unfold front
    rw [progEq (frontBody t price)]
    simp only [List.append_assoc]
  refine ⟨_,k,?_,b,?_,p.tracked ht g (addr (frontBody t price)+StencilCode.size (StencilStartup.cmd t))⟩
  · rw [PortController.step,prog]
    exact r
  · rw [freshEnd];rfl


theorem trackedStart (t : Table) (price : Cmd) (C : Nat) (back : Program)
    (x : Ctrl F P) (h : Resume sc u x) (l : u.Legal) (e : u.m%2=0)
    (pass : SignedPass price C (fromResume t h l e)) :
    ∃ y j, Segment (PortController.step (readyBody t ((price ;;ₚ stamp t) ;;ₚ slots t) ++ back) sc u) x y j ∧
      j ≤ (C+3000)*(u.m*(64*u.n)*(64*u.n)) ∧ y.pc=addr (readyBody t ((price ;;ₚ stamp t) ;;ₚ slots t)) ∧
        Tracked t (fromResume t h l e) y := by
  obtain ⟨y,r,p⟩ := slotStockRun h l e pass
  obtain ⟨j,b,f⟩ := bootSegment r h.pc
    (StencilCode.emit (StencilStartup.cmd t) (addr (frontBody t ((price ;;ₚ stamp t) ;;ₚ slots t))) ++ back)
  rw [←List.append_assoc] at f
  obtain ⟨z,k,g,a,c,m⟩ := trackedSegment t ((price ;;ₚ stamp t) ;;ₚ slots t) back (p.atPC (addr (frontBody t ((price ;;ₚ stamp t) ;;ₚ slots t)))) rfl rfl
  refine ⟨z,_,join f g,?_,c,m⟩
  have n : 64*u.n ≤ u.m*(64*u.n) := by simpa using Nat.mul_le_mul_right (64*u.n) l.1
  have u' := Nat.mul_le_mul_right (64*u.n) n
  change k≤StencilStartup.fee u.n at a
  rw [StencilStartup.fee,Nat.pow_two] at a
  rw [Nat.add_mul C] at b
  rw [Nat.add_mul C]
  omega

variable [DecidableEq P]

theorem fullTracked (t : Table) (price : Cmd) (C : Nat) (back : Program) (sc : Scalars P)
    (l : u.Legal) (e : u.m%2=0) (big : 4≤u.m) (pass : UniformPrice price C) :
    ∃ x, ∃ h : Resume sc u x, ∃ y j,
      Segment (PortController.step (readyBody t ((price ;;ₚ stamp t) ;;ₚ slots t) ++ back) sc u) u.start y j ∧
      j≤preambleCost C u.m u.n ∧ y.pc=addr (readyBody t ((price ;;ₚ stamp t) ;;ₚ slots t)) ∧ Tracked t (fromResume t h l e) y := by
  obtain ⟨x,i,g,b,h⟩ := liveLarge (continuation t ((price ;;ₚ stamp t) ;;ₚ slots t) back) sc l e big
  change Segment (PortController.step (PortPivot.body (continuation t ((price ;;ₚ stamp t) ;;ₚ slots t) back)) sc u) u.start x i at g
  rw [readyEq] at g
  obtain ⟨y,j,r,c,f,q⟩ := trackedStart t price C back x h l e (pass F P _)
  exact ⟨x,h,y,_,join g r,preambleBound (Nat.lt_of_lt_of_le l.1 l.2.1) b c,f,q⟩

end PortChart
