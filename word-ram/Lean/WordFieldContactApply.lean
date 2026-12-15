import WordFieldDonorPolish
import PortPivotLoop

/-! Rebase the numeric pivot-queue loop without the old real-price
controller's prefix. All branches are emitted by PortChart and all
edits consume the physical queue produced by the support peel. -/
namespace WordRAM.FieldCPU.ContactApply
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart (Runs tape test loop seq)
open PortScanArena (lift liftRun)
open PortBill (physical)
open StencilRelink (Buffer)
open StencilPivotCursor (Stable)
open StencilPivotQueue (Queue Pairs)
open FiveBound (width)
open FiveStore (eval)
open RollKernel (Recipe)
open RollCode (Tape pack)
open PortPivotSeries (store Legal)
set_option maxRecDepth 9200
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

def body {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) :=
  seq (lift StencilPivotFetch.cmd)
    (seq (lift (StencilPivotBuild.cmd a.tab)) (seq (lift (PortDispatch.cmd a)) (lift (StencilPivotFetch.seek a.tab))))

def repeatPairs {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) := loop (.le 12 11) (body a)
def command {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) :=
  seq (lift (StencilPivotFetch.seek a.tab)) (repeatPairs a)

theorem commandClean {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : ChartNative.Clean (command a) :=
  .seq (.lift _) (.loop (fun _=>rfl) (.seq (.lift _) (.seq (.lift _) (.seq (.lift _) (.lift _)))))

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {S : FiveStore.Store F} {l D : Nat}

theorem runTape (a : Recipe .rect (2*l) (4*l+1)) (xs : Pairs)
    (ready : StencilPivotFetch.Ready a.tab S (physical u.n) (width u.n) D (tape x) xs)
    (legal : Legal (physical u.n) (eval S) xs) :
    ∃ y,Runs sc u (repeatPairs a) x y (PortPivotLoop.duration a u.n S xs+1) ∧
      Buffer a.tab (store u.n S xs) (physical u.n) (width u.n) D (tape y) ∧
      Queue a.tab (physical u.n) D (tape y) [] ∧ Stable a.tab (physical u.n) D (tape x) (tape y) ∧
      y.value=x.value ∧ y.result=x.result := by
  induction xs generalizing x S with
  | nil =>
    have stop : test x (.le 12 11) := StencilPivotFetch.empty ready
    exact ⟨x,PortChart.Runs.stop sc u stop (body a),ready.buffer,ready.queue,Stable.refl _ _ _ _,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨d,r⟩:=p
    have openGate : ¬test x (.le 12 11) := Nat.not_le_of_lt (StencilPivotFetch.more ready)
    obtain ⟨X,consume,b,q,d',r',before⟩:=StencilPivotFetch.consume ready
    have room:=PortDispatch.capacity u.n
    obtain ⟨G,build,v⟩:=StencilPivotBuild.run b room (d'.symm ▸ legal.1)
      (r'.symm ▸ legal.2.1) (by rw [d',r'];exact legal.2.2.1)
    rw [d',r'] at v
    obtain ⟨Y,B,j,edit,dispatch,live,frame⟩:=PortDispatch.rank a u.n v.buffer v.args v.tag
    have tick : FiveStoreBudget.tick (width u.n) S (FivePivot.op (eval S) d r)=
        some (PortPivotBook.result u.n S d r,PortPivotLocal.times u.n S d r) := by
      rw [PortPivotBook.result,PortPivotLocal.times,ite_eq_right legal.2.2.1,ite_eq_right legal.2.2.1];rfl
    unfold FivePivot.op at tick
    rw [edit] at tick
    have eq:=Prod.mk.inj (Option.some.inj tick)
    obtain ⟨next,seek,both,frame'⟩:=StencilPivotFetch.prepare live (q.hold (v.frame.trans frame))
    let y:=pack x next x.pc
    have later : Legal (physical u.n) (eval B) xs := by
      rw [eq.1,PortPivotBook.pivot _ legal.2.2.1]
      exact legal.2.2.2
    obtain ⟨z,tail,held,queue,stable,val,res⟩:=ih (x:=y) both later
    have current : Runs sc u (body a) x y (5+(StencilPivotBuild.factor a.tab*(physical u.n*width u.n)+
        (StencilEdit.fee a (physical u.n) (width u.n) j+18+StencilPivotFetch.fee (physical u.n)))) :=
      (liftRun sc u consume).seq ((liftRun sc u build).seq ((liftRun sc u dispatch).seq (liftRun sc u seek)))
    have all:=PortChart.Runs.again openGate current tail
    have bill : 5+(StencilPivotBuild.factor a.tab*(physical u.n*width u.n)+
        (StencilEdit.fee a (physical u.n) (width u.n) j+18+StencilPivotFetch.fee (physical u.n)))+
        2+(PortPivotLoop.duration a u.n B xs+1)=PortPivotLoop.duration a u.n S ((d,r)::xs)+1 := by
      rw [eq.1,eq.2,PortPivotLoop.duration,PortPivotLocal.execution,ite_eq_right legal.2.2.1,PortPivotGate.charge]
      omega
    rw [bill] at all
    rw [eq.1] at held
    exact ⟨z,all,held,queue,before.trans ((Stable.frame (v.frame.trans (frame.trans frame'))).trans stable),val,res⟩

theorem explicit (a : Recipe .rect (2*l) (4*l+1)) (xs : Pairs)
    (buffer : Buffer a.tab S (physical u.n) (width u.n) D (tape x))
    (queue : Queue a.tab (physical u.n) D (tape x) xs) (legal : Legal (physical u.n) (eval S) xs) :
    ∃ y,Runs sc u (command a) x y (StencilPivotFetch.fee (physical u.n)+PortPivotLoop.duration a u.n S xs+1) ∧
      Buffer a.tab (store u.n S xs) (physical u.n) (width u.n) D (tape y) ∧
      Queue a.tab (physical u.n) D (tape y) [] ∧ Stable a.tab (physical u.n) D (tape x) (tape y) ∧
      y.value=x.value ∧ y.result=x.result := by
  obtain ⟨Y,prep,go,keep⟩:=StencilPivotFetch.prepare buffer queue
  obtain ⟨y,trace,buf,empty,stable,v,r⟩:=runTape (sc:=sc) (x:=pack x Y x.pc) a xs go legal
  exact ⟨y,((liftRun sc u prep).seq trace).mono (by omega),buf,empty,(Stable.frame keep).trans stable,v,r⟩

#print axioms explicit
end WordRAM.FieldCPU.ContactApply

namespace WordRAM.FieldCPU.ContactApply
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape)
open FiveStore (eval)
open StencilRelink (Buffer)
open StencilPivotCursor (Stable)
open StencilPivotQueue (Queue Pairs)
open PortBill (physical)
open FiveBound (width)
open PortPivotSeries (store Legal)
set_option maxRecDepth 9000
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

def fee {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) {F : Type}
    [Lean.Grind.Field F] [DecidableEq F] (n : Nat) (S : FiveStore.Store F) (xs : Pairs) :=
  StencilPivotFetch.fee (physical n)+PortPivotLoop.duration a n S xs+1

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {S : FiveStore.Store F} {l b f D n ret : Nat}

theorem native (sc : Scalars P) (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (xs : Pairs) (buffer : Buffer a.tab S (physical u.n) (width u.n) D (tape x))
    (queue : Queue a.tab (physical u.n) D (tape x) xs) (legal : Legal (physical u.n) (eval S) xs)
    (pre : Start (ChartNative.code (command a) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : Small b (n+fee a u.n S xs)) :
    ∃ y j,Run C ⟨image b C u,weights⟩ (ChartNative.code (command a) front ret back)
      (state C H (jump x front.length)) (.step (state C H (jump y ret))) j ∧
      j≤fee a u.n S xs+1 ∧
      Buffer a.tab (store u.n S xs) (physical u.n) (width u.n) D (tape y) ∧
      Queue a.tab (physical u.n) D (tape y) [] ∧ Stable a.tab (physical u.n) D (tape x) (tape y) ∧
      eval (store u.n S xs)=PortPivotSeries.ambient (eval S) xs ∧
      y.value=x.value ∧ y.result=x.result ∧
      Start (ChartNative.code (command a) front ret back) u (jump y ret) (n+fee a u.n S xs) := by
  obtain ⟨y,g,live,empty,frame,val,res⟩:=explicit a xs buffer queue legal (sc:=sc)
  obtain ⟨j,paid,endAt,run⟩:=ChartNative.run C H weights front back ret _ (commandClean a) g pre room
  have bound (v : Nat) (v0 : v≤n+j) : v≤n+fee a u.n S xs := by unfold fee;omega
  exact ⟨y,j+1,run,by unfold fee;omega,live,empty,frame,PortPivotSeries.agreement _ legal,val,res,
    ⟨⟨by change ret≤_;omega,fun i=>bound _ (endAt.moves.2 i)⟩,bound _ endAt.prog,
      bound _ endAt.rows,bound _ endAt.pairs,bound _ endAt.columns⟩⟩

#print axioms native
end WordRAM.FieldCPU.ContactApply
