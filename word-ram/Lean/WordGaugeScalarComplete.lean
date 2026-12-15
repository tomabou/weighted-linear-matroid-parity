import WordGaugeScalarEmit
import WordGaugeClassify
import WordLinearRow
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open Balanced (Extend goal Exact)

structure Protected (old y:Mem b) : Prop where
  other : ∀a,a≠.gram→y a=old a
  page : ∀p,Small b p→p≠20→p≠21→p≠24→p≠25→∀i d,get y .gram p i d=get old .gram p i d

def Stable (old y:Mem b) :=
  ∀p,Small b p→p≠24→∀i d,get y .gram p i d=get old .gram p i d

theorem liftExtend (e : Extend old w (axes x) r) (sf : Stable old h)
    (small : Small b 66) : Extend h w (axes x) r := by
  have eq:=sf 1 (small.down (by decide)) (by decide)
  have op {n i j:Nat} {z:Int} (a : Op old n i j z) : Op h n i j z :=
    ⟨a.base,(eq _ _).trans a.left,(eq _ _).trans a.right,(eq _ _).trans a.op,a.pm⟩
  refine ⟨⟨fun i hi=>op (e.links _ hi),fun i hi=>op (e.roll _ hi),
    fun i hi=>op (e.leaf _ hi)⟩,fun i hi=>(eq _ _).trans (e.rev _ hi),
    fun i hi=>op (e.dbl _ hi),?_⟩
  intro i hi
  rw [eq];exact op (e.aim _ hi)

theorem liftExact (e : Exact sc old x n r) (sf : Stable old h)
    (small : Small b 66) : Exact sc h x n r := by
  have eq:=sf 1 (small.down (by decide)) (by decide)
  have row := sf 0 small_zero (by decide)
  have funs : get h .gram 0=get old .gram 0 := funext fun i=>funext fun j=>row i j
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i mi;rw [eq,funs];exact e.axis i mi
  · rw [funs];exact e.cut
  · intro i mi;rw [eq,funs];exact e.row i mi
  rw [funs];exact e.aim

def ready : Cmd := .both start batch
def program : Cmd := .both ready (.both catalog emit)
def charge (x:Sheet F P) (n:Nat) :=
  ((53+(4+(axes x).length*92))+(4+count x*181))+(listing x+fee (total x) n)

theorem run (ok : Ready sc u x) (cfg:Config ρ x B r n K)
    (src : Main.Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (low : Exact sc old x n r) (room:Small b (n+1)) :
    ∃z y:Mem b,Exec old ρ program z (charge x n) ∧ Protected old z ∧
      Exact sc y x n r ∧ Data sc x y r n K ∧
      GaugeRelocated.Source z (total x) n K (tag y x r) (amount y x r) := by
  obtain ⟨a,e₁,p,fr⟩:=load cfg.toConst src cfg.top cfg.base
  have v:=liftExtend tape fr cfg.space
  obtain ⟨y,e₂,g,h,l⟩:=batchRun ok v cfg.toSafe p cfg.countAt
  have sf : Stable old y := by
    intro i si ne j d
    have mod : WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j := Fin.ext (idx_eq (WordRAM.idx b j).isLt)
    rw [←fr i si ne j d]
    unfold get;rw [←mod]
    exact g i si _ (WordRAM.idx b j).isLt d (.inl ne)
  have keep : Exec old ρ ready y _ := .both e₁ e₂
  have raw : y .digit=old .digit:=Linear.untouched _ keep (by simp [ready,start,spawn,copy,batch,merge,Linear.Avoid])
  have sy : Main.Source sc x y B r := by
    refine ⟨src.size,src.dense,?_⟩
    intro i mi
    rw [sf _ (cfg.space.down (by decide)) (by decide)]
    unfold get;rw [raw];exact src.sound _ mi
  have ty:=liftExtend tape sf cfg.space
  have ly:=liftExact low sf cfg.space
  have val:=data sy ty cfg ly.toSource h l
  obtain ⟨u,e₃,k⟩:=catalogAt sy ty cfg
  obtain ⟨z,e₄,s,output⟩:=emitAt cfg val k room
  have result : Exec old ρ program z (charge x n) := .both keep (.both e₃ e₄)
  refine ⟨z,y,result,⟨?_,?_⟩,ly,val,output⟩
  · intro bank ne
    apply Linear.untouched _ result
    simp only [program,ready,start,spawn,copy,batch,merge,catalog,writeAxis,writeGoal,
      emit,Ingest.plane,Ingest.cell,Linear.Avoid,and_self]
    exact Ne.symm ne
  intro p sp a b c d i j
  rw [s p sp a b d,sf p sp c]

def Exchange (sc:Scalars P) (u:Input F P) (c:Cursor sc u) (v:Nat→Nat→Nat) (p:Nat→Int) :=
  ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
    i<(axes (after c)).length ∧
    let w := baseBook c
    let a := fromAxis c i
    let k := fromCut c j
    (w.p (tip w k)+Spine.depths w (tip w k)+(w.p a-Spine.depths w a)=0) ↔
      (∀d<grand u,v i d=v ((axes (after c)).length+j) d) ∧ p i=p ((axes (after c)).length+j)

theorem compare (src:Main.Source sc (after c) old B r)
    (low:Exact sc y (after c) (grand u) r) (d:Data sc (after c) y r (grand u) K) :
    Exchange sc u c (tag y (after c) r) (amount y (after c) r) := by
  intro i j hj on
  have mem:=key_mem hj
  rw [key_dense c hj] at mem
  have mi:=((WordRelative.Source.cycle c).2.2.2.2.1.state.mounted.st.escrow.toNetwork.loc.scope _ mem _ on)
  have lt:=(src.dense _).mp mi
  have ip:i<total (after c):=by unfold total;omega
  have jp:(axes (after c)).length+j<total (after c):=by unfold total;omega
  refine ⟨lt,?_⟩
  dsimp only
  have test:=low.compare hj on
  dsimp only at test
  rw [test]
  have l:=d.val i ip
  have z:=d.val _ jp
  rw [price,ite_eq_left lt] at l
  rw [price,ite_eq_right (by omega),Nat.add_sub_cancel_left,key_dense _ hj] at z
  have both : (H (after c).book i).main = (goal (after c).book j).main ↔
      amount y (after c) r i=amount y (after c) r ((axes (after c)).length+j) := by
    have lr:=WordSize.Axis.ordered (sc:=sc) (x:=(H (after c).book i).main)
      (y:=(goal (after c).book j).main) l z
    have rl:=WordSize.Axis.ordered (sc:=sc) (x:=(goal (after c).book j).main)
      (y:=(H (after c).book i).main) z l
    grind only
  rw [both,and_comm]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have u₁:=d.low i ip t ht
  have u₂:=d.low _ jp t ht
  unfold tag
  unfold row at u₁ u₂ ⊢
  rw [fromKey hj] at u₂ ⊢
  rw [handleAt,ite_eq_left lt] at u₁ ⊢
  unfold aimSlot at u₂ ⊢
  omega

#print axioms run
#print axioms compare
end WordRAM.Native.Low32.Flat.Main
