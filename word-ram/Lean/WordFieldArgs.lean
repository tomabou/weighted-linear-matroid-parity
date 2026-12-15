import WordFieldMove
import RollTally
/-! Install all launch header offsets by unary loops. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

open PortController (grand)
open ParityPriceDigits (count)
open PortPivot (trail lead)
def arena (T : TensorBlocks.Table) (D : Job F P) := directory T D.u.n

def rawArgs (T : TensorBlocks.Table) : List Atom :=
 [.mov 1 37,.set 10 (header T+8),.set 12 (header T+8),.set 13 (header T+8),
  .mov 17 4,.mov 18 4,.mov 19 30,.mov 20 4,.mov 21 4,.set 22 0,.mov 23 43,.mov 24 50]
def turn := StencilCode.Cmd.loop 24 49 (block [.inc 22,.mov 24 49])
def byLabel (T : TensorBlocks.Table) :=
  block (rawArgs T) ;;ₜ turn ;;ₜ StencilBump.cmd 18 0 ;;ₜ
    StencilBump.cmd 20 32 ;;ₜ StencilBump.cmd 21 31

structure Args (T : TensorBlocks.Table) (D : Job F P) (X Y : Tape F) : Prop where
  same : Y.mem=X.mem
  high : ∀i,27≤i → Y.ix i=X.ix i
  height : Y.ix 0=D.u.m
  endAt : Y.ix 6=D.E
  dim : Y.ix 1=D.N
  cnt : Y.ix 17=count D.u
  total : Y.ix 18=grand D.u
  line : Y.ix 19=D.d.line
  mate : Y.ix 20=count D.u+D.d.mate
  top : Y.ix 21=count D.u+D.d.top
  rot : Y.ix 22=(decide (trail D.u D.d.line=2*D.d.line)).toNat
  span : Y.ix 23=PortController.span D.u

theorem turnRun (a : Mapped D X) (T : TensorBlocks.Table) :
    let W:=after X (rawArgs T)
    ∃ Y,Runs turn W Y 5 ∧ Y.mem=W.mem ∧ (∀i,i≠22 → i≠24 → Y.ix i=W.ix i) ∧
       Y.ix 22=(decide (trail D.u D.d.line=2*D.d.line)).toNat := by
  let W:=after X (rawArgs T)
  have t : W.ix 24=trail D.u D.d.line:=a.trail
  have l : W.ix 49=lead D.u D.d.line:=a.lead
  have z : W.ix 22=0:=rfl
  unfold W at t l
  rcases PortPivot.order D.u D.d.line with ⟨e,f⟩|⟨e,f⟩
  · refine ⟨W,⟨1,.stop (by omega),by decide⟩,rfl,fun _ _ _=>rfl,?_⟩
    rw [z,show decide (trail D.u D.d.line=2*D.d.line)=false from decide_eq_false (by omega)]
    rfl
  · let L:List Atom:=[.inc 22,.mov 24 49]
    have w:=straight W L
    obtain ⟨j,g,b⟩:=w
    have q : (after W L).ix 24=(after W L).ix 49 := rfl
    refine ⟨after W L,⟨_,.again (by omega) g (.stop (Nat.le_of_eq q.symm)),by change j≤2 at b;omega⟩,
      rfl,?_,?_⟩
    · intro i x y;simp [L,W,after,act,setI,ParityMachine.put,x,y]
    rw [show decide (trail D.u D.d.line=2*D.d.line)=true from decide_eq_true f]
    rfl

theorem readyArgs (a : Mapped D X) (T : TensorBlocks.Table) :
    ∃ Y, Runs (byLabel T) X Y (12*D.N+23) ∧ Args T D X Y ∧
       Y.ix 10=header T+8 ∧ Y.ix 12=header T+8 ∧ Y.ix 13=header T+8 := by
  let W:=after X (rawArgs T)
  obtain ⟨L,rr,m,f,v⟩:=turnRun a T
  have mo : L.ix 0=D.u.m := (f _ (by decide) (by decide)).trans a.height
  obtain ⟨U,r,u⟩:=StencilBump.run (d:=0) (by decide : 18≠7) (by decide) (by decide) mo
  have ma : U.ix 32=D.d.mate := (u.fixed _ (by decide) (by decide)).trans
    ((f _ (by decide) (by decide)).trans a.mate)
  obtain ⟨V,s,h⟩:=StencilBump.run (d:=32) (by decide : 20≠7) (by decide) (by decide) ma
  have toP : V.ix 31=D.d.top := (h.fixed _ (by decide) (by decide)).trans
    ((u.fixed _ (by decide) (by decide)).trans ((f _ (by decide) (by decide)).trans a.top))
  obtain ⟨Y,t,k⟩:=StencilBump.run (d:=31) (by decide : 21≠7) (by decide) (by decide) toP
  have fixed (i : Nat) (off : i≠7∧i≠18∧i≠20∧i≠21∧i≠22∧i≠24) : Y.ix i=W.ix i := by
    rw [k.fixed _ (by omega) (by omega),h.fixed _ (by omega) (by omega),
      u.fixed _ (by omega) (by omega),f _ (by omega) (by omega)]
  refine ⟨Y,((straight X _).seq (rr.seq (r.seq (s.seq t)))).mono ?_,
      ⟨k.mem.trans (h.mem.trans (u.mem.trans m)),?_,(fixed 0 (by decide)).trans a.height,(fixed 6 (by decide)).trans a.endAt,
       (fixed 1 (by decide)).trans a.size,(fixed 17 (by decide)).trans a.countAt,?_,
       (fixed 19 (by decide)).trans a.line,?_,?_,?_,(fixed 23 (by decide)).trans a.last⟩,
      fixed 10 (by decide),fixed 12 (by decide),fixed 13 (by decide)⟩
  · have := D.offer.row;have := D.offer.col;have := D.m
    simp only [rawArgs,List.length_cons,List.length_nil,StencilBump.fee,Job.N];omega
  · intro i hi
    rw [fixed i (by omega)]
    simp [W,rawArgs,after,act,setI,ParityMachine.put,show i≠1 by omega,show i≠10 by omega,show i≠12 by omega,show i≠13 by omega,show i≠17 by omega,show i≠18 by omega,show i≠19 by omega,show i≠20 by omega,show i≠21 by omega,show i≠22 by omega,show i≠23 by omega,show i≠24 by omega]
  · rw [k.fixed _ (by decide) (by decide),h.fixed _ (by decide) (by decide),u.value,
      f _ (by decide) (by decide)]
    exact congrArg (·+D.u.m) a.countAt
  · rw [k.fixed _ (by decide) (by decide),h.value,u.fixed _ (by decide) (by decide),
      f _ (by decide) (by decide)]
    exact congrArg (·+D.d.mate) a.countAt
  · rw [k.value,h.fixed _ (by decide) (by decide),u.fixed _ (by decide) (by decide),
      f _ (by decide) (by decide)]
    exact congrArg (·+D.d.top) a.countAt
  rw [k.fixed _ (by decide) (by decide),h.fixed _ (by decide) (by decide),
    u.fixed _ (by decide) (by decide),v]

#print axioms readyArgs
end Gauss
end WordRAM.FieldCPU
