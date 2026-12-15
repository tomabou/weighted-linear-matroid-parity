import WordFieldArgs
import WordFieldScatter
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

def byOffset := StencilCode.Cmd.part (RollTally.tally 10 1 14) ;;ₜ
  .part (RollTally.tally 12 1 17) ;;ₜ .part (RollTally.tally 13 1 18)
def heads (T : TensorBlocks.Table) := byLabel T ;;ₜ byOffset ;;ₜ scatter

structure Header (T : TensorBlocks.Table) (D : Job F P) (X Y : Tape F) : Prop where
  same : Y.mem=X.mem
  high : ∀ i,28≤i → i<arena T D+11*D.N → Y.ix i=X.ix i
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
  key : Y.ix 12=arena T D+14*D.N
  next : Y.ix 13=arena T D+15*D.N
  ptr : ∀i<D.N,Y.ix (Native.Pane.key (arena T D) D.N i)=Native.Pane.address (arena T D) D.N i
  tags : ∀i<D.N,Y.ix (Native.Pane.address (arena T D) D.N i+2)=fill (PortController.span D.u) D.N i

theorem tally (X : Tape F) (d r : Nat) (off : d≠4) (ne : 1≠d) (h : X.ix 1=N) :
    ∃ Y,Runs (.part (RollTally.tally d 1 r)) X Y (N*(r+3)+2) ∧
       RollTally.Tallying X d r N Y := by
  obtain ⟨Y,⟨j,g,l⟩,q⟩:=RollTally.run X off (by decide : 1≠4) ne r
  rw [h] at l q
  exact ⟨Y,⟨j,.part g,l⟩,q⟩

theorem offsets (a : Mapped D X) (l : D.header=header T) :
    ∃ Y, Runs (heads T) X Y (80*D.N+36) ∧ Header T D X Y := by
  obtain ⟨U,run,u,a₁,a₂,a₃⟩:=readyArgs a T
  obtain ⟨V,r,v⟩:=tally U 10 14 (by decide) (by decide) u.dim
  have n₁ := (v.fixed 1 (by decide) (by decide)).trans u.dim
  obtain ⟨W,s,w⟩:=tally V 12 17 (by decide) (by decide) n₁
  have n₂ := (w.fixed 1 (by decide) (by decide)).trans n₁
  obtain ⟨Z,t,z⟩:=tally W 13 18 (by decide) (by decide) n₂
  have n₃ := (z.fixed 1 (by decide) (by decide)).trans n₂
  have lo : 64≤arena T D+11*D.N := (gap D l).1
  have shift : arena T D=header T+8+3*D.N:=rfl
  have p : Z.ix 10=arena T D+11*D.N:=by
    rw [z.fixed _ (by decide) (by decide),w.fixed _ (by decide) (by decide),v.acc,a₁];omega
  have q : Z.ix 12=arena T D+14*D.N:=by
    rw [z.fixed _ (by decide) (by decide),w.acc,v.fixed _ (by decide) (by decide),a₂];omega
  have n : Z.ix 13=arena T D+15*D.N:=by
    rw [z.acc,w.fixed _ (by decide) (by decide),v.fixed _ (by decide) (by decide),a₃];omega
  have fixed (i : Nat) (off : i≠4∧i≠10∧i≠12∧i≠13) : Z.ix i=U.ix i := by
    rw [z.fixed _ (by omega) (by omega),w.fixed _ (by omega) (by omega),
      v.fixed _ (by omega) (by omega)]
  obtain ⟨Y,e,h⟩:=scatterRun (by omega : 42≤arena T D+11*D.N) n₃ p q
    ((fixed 23 (by decide)).trans u.span) D.dim
  have touch (i : Nat) (bound : (i<24 ∨ 27<i)∧i<arena T D+11*D.N) :
      Y.ix i=Z.ix i:=h.keep _ bound.1 (Or.inl bound.2)
  have kept (i : Nat) (bound : (i<24 ∨ 27<i)∧i<arena T D+11*D.N)
      (off : i≠4∧i≠10∧i≠12∧i≠13) : Y.ix i=U.ix i := (touch _ bound).trans (fixed _ off)
  refine ⟨Y,(run.seq ((r.seq (s.seq t)).seq e)).mono (by omega),
    h.same.trans (z.mem.trans (w.mem.trans (v.mem.trans u.same))),?_,
    (kept 0 (by omega) (by decide)).trans u.height,(kept 6 (by omega) (by decide)).trans u.endAt,(touch 1 (by omega)).trans n₃,
    (kept 17 (by omega) (by decide)).trans u.cnt,(kept 18 (by omega) (by decide)).trans u.total,
    (kept 19 (by omega) (by decide)).trans u.line,(kept 20 (by omega) (by decide)).trans u.mate,
    (kept 21 (by omega) (by decide)).trans u.top,(kept 22 (by omega) (by decide)).trans u.rot,
    (kept 23 (by omega) (by decide)).trans u.span,(touch 12 (by omega)).trans q,
    (touch 13 (by omega)).trans n,h.map,h.tag⟩
  intro i hi lt
  exact (kept i (by omega) (by omega)).trans (u.high i (by omega))

#print axioms offsets
end Gauss
end WordRAM.FieldCPU
