import WordGrowColdBoard
import WordGrowColdSweep
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace ColdRows
open WordBootCursor (write bump write_read write_other bump_read bump_other addAt)
open WordBootGate (save captured)
open WordBootPrimaryCPU (diff diff_eval)
open WordRelative.Source (Good boot seed)
open PortChart.Exit
open PortController (grand)
open FieldCPU.Repair.Reseat (At)
open FieldCPU.Arena (liftTape)
variable {ok:Good T sc inp (boot T sc inp)} {η:State b f}

theorem axis (ok:Good T sc inp (boot T sc inp)):
    (seed ok).x.line.desk.shelf.axes=(seed ok).x.line.desk.shelf.B++(seed ok).x.line.desk.shelf.N:=by
  have e:(seed ok).x.line.desk.shelf.D=[]:=rfl
  have f:(seed ok).x.line.desk.shelf.E=[]:=rfl
  rw [Shelf.axes,Shelf.rows,Shelf.cols,e,f,List.append_nil,List.append_nil]

theorem capacity (ok:Good T sc inp (boot T sc inp)) (leg:inp.Legal):
    (seed ok).x.line.desk.shelf.axes.length≤physical inp.n:=by
  have h:=RoundState.countAxes (seed ok).ok.state.mounted.st (seed ok).ok.state.even
  have f:(seed ok).x.book.cs=[]:=rfl
  rw [f,List.length_nil,Nat.add_zero] at h
  have s:=(WordAudit.sizes leg).2.1
  omega

theorem price (ok:Good T sc inp (boot T sc inp)) (leg:inp.Legal):
    fee (seed ok).x (physical inp.n)≤78*physical inp.n+31:=by
  have le:=capacity ok leg
  rw [axis ok,List.length_append] at le
  unfold fee
  omega

structure Landed (b n p:Nat) (T:TensorBlocks.Table) (prog:List Code)
    (inp:Input F P) (s:Sheet F P) (x:Ctrl F P) (S:FiveStore.Store F) (w:Nat) (X Z:Tape F):Prop where
  start:Start prog inp (pack x Z p) n
  buffer:Buffer T S (physical inp.n) w (directory T inp.n) Z
  dir:Directory b n (directory T inp.n) (physical inp.n) Z s.line id
  sealKeep:Seal.kept (directory T inp.n) (physical inp.n) inp Z
  table:∀i,27≤i → Z.ix i=X.ix i
  same:Z.mem=X.mem
  g:Z.ix 16=grand inp
  dim:Z.ix 19=physical inp.n

theorem landing (st:Start prog inp (pack x X pc) n)
    (buf:Buffer T S (physical inp.n) w (directory T inp.n) X)
    (d:Directory b n (directory T inp.n) (physical inp.n) X s.line id)
    (sealKeep:Seal.kept (directory T inp.n) (physical inp.n) inp X)
    (high:directory T inp.n+64*physical inp.n≤X.ix (header T+1))
    (fit:p≤n) (original:lower b C (pack x X pc)=σ)
    (leg:inp.Legal) (g:index η 16=grand inp) (dim:index η 19=physical inp.n)
    (data:η.data=σ.data) (out:η.out=σ.out)
    (fixed:∀i,Small b i→i≠16→i≠19→index η i=index σ i)
    (ends:Clean η τ):
    ∃Z,lower b C (pack x Z p)=Ordinary.go τ p ∧ Landed b n p T prog inp s x S w X Z:=by
  let D:=directory T inp.n
  let N:=physical inp.n
  have low:=StencilQuiet.low T
  have hd:27≤D:=by unfold D directory;omega
  have large:D+16*N≤n:=d.hi
  have see:Small b 26:=d.cap.down (by omega)
  have old:= (Flow.Fuse.Stage.clean C st d.cap see).2
  rw [original] at old
  have keep (i:Nat) (si:Small b i) (safe:i<10 ∨ 19<i):index τ i=X.ix i:=
    (ends.keep i si (by omega)).trans ((fixed i si (by omega) (by omega)).trans (old i si))
  have table (i:Nat) (l:27≤i):(liftTape X (Ordinary.go τ p)).ix i=X.ix i:=by
    unfold liftTape
    dsimp only
    split
    · exact keep i (by assumption) (by omega)
    rfl
  have g₀:index τ 16=grand inp:=(ends.keep 16 (see.down (by decide)) (by decide)).trans g
  have n₀:index τ 19=N:=(ends.keep 19 (see.down (by decide)) (by decide)).trans dim
  have obs:Shown C x T N D X (Ordinary.go τ p) n:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro i si pin
      unfold Arena.pinned at pin
      exact keep i si (by omega)
    · change τ.data=_
      rw [ends.data,data,←original]
      rfl
    · change τ.out=_
      rw [ends.out,out,←original]
      rfl
    intro i si
    change index τ i≤n
    by_cases zero:10≤i ∧ i≤13
    · rw [ends.clear _ zero.1 zero.2];omega
    by_cases gs:i=16
    · subst i;rw [g₀]
      have sv:32*grand inp≤N:=(WordAudit.sizes leg).2.1
      omega
    by_cases ns:i=19
    · subst i;rw [n₀];omega
    rw [ends.keep i si (by omega),fixed i si gs ns,old i si]
    exact st.moves.2 _
  have next:=Consult.Track.startAt st (Nat.le_refl n) fit
  have pos:(Ordinary.go τ p).pc.val=p:=idx_eq (d.cap.down fit)
  obtain ⟨unpack,actual,refined⟩:=Arena.unpack obs pos next buf
  have dir:=Flow.Fuse.Stage.up d (fun i h=>table i (by omega)) (Nat.le_refl n) d.cap
  refine ⟨_,unpack,actual,refined,dir,?_,table,rfl,?_,?_⟩
  · exact ⟨(table (Seal.slot D N) (by unfold Seal.slot;omega)).trans sealKeep.1,
      (table (Seal.slot D N+1) (by unfold Seal.slot;omega)).trans sealKeep.2⟩
  · exact (ite_eq_left (show 16<2^b from see.down (by decide))).trans g₀
  exact (ite_eq_left (show 19<2^b from see.down (by decide))).trans n₀

theorem install (site:At p (plan T p) prog) (leg:inp.Legal)
    (st:Start prog inp (pack x X pc) n)
    (buf:Buffer T S (physical inp.n) w (directory T inp.n) X)
    (d:Directory b n (directory T inp.n) (physical inp.n) X (seed ok).x.line id)
    (sealKeep:Seal.kept (directory T inp.n) (physical inp.n) inp X)
    (high:directory T inp.n+64*physical inp.n≤X.ix (header T+1))
    (fit:p+47≤n) (original:lower b C (pack x X pc)=σ)
    (g:index η 16=grand inp) (dim:index η 19=physical inp.n)
    (data:η.data=σ.data) (out:η.out=σ.out)
    (fixed:∀i,Small b i→i≠16→i≠19→index η i=index σ i)
    (cn:Const H.env) (zero:atReg H.env .inner 0)
    (left:atReg H.env .ti inp.m)
    (right:atReg H.env .tj (seed ok).x.line.desk.shelf.N.length)
    (count:get H.main .gram 5 0 9=0):
    ∃Z G,Run C I prog (atPC η H p) (.step (FieldCPU.state C G (pack x Z (p+47))))
       (fee (seed ok).x (physical inp.n)) ∧
      Landed b n (p+47) T prog inp (seed ok).x x S w X Z ∧ Receipt H G (seed ok).x:=by
  have old:=(Flow.Fuse.Stage.clean C st d.cap (cn.space.down (by decide))).2
  rw [original] at old
  have same (j:Nat) (sm:Small b j) (l:27≤j):index η j=X.ix j:=
    (fixed j sm (by omega) (by omega)).trans (old j sm)
  have h:=StencilQuiet.low T
  have head:Small b (header T+5):=d.cap.down (by have l:=d.hi;unfold directory at l;omega)
  have dim₀:index η (header T)=physical inp.n:=(same _ (head.down (by omega)) h).trans buf.live.dim
  have ptr:directory T inp.n=index η (header T+5)+physical inp.n:=by
    rw [same _ head (by omega)];exact buf.ptr
  have sz:(seed ok).x.line.desk.shelf.B.length=inp.m:=by
    simpa [Input.rows] using (seed ok).ok.state.mounted.st.armed.ready.table.real.1
  have ti:atReg H.env .ti (seed ok).x.line.desk.shelf.B.length:=by rw [sz];exact left
  obtain ⟨τ,G,run,ends,receipt⟩:=board (C:=C) (I:=I) site (d.cap.down fit) d same head dim₀
    ptr (axis ok) (capacity ok leg) rfl count cn zero ti right
  obtain ⟨Z,eq,land⟩:=landing st buf d sealKeep high fit original leg g dim data out fixed ends
  refine ⟨Z,G,?_,land,receipt⟩
  unfold FieldCPU.state;rw [eq]
  exact run

#print axioms install
end ColdRows
end WordRAM.Native.Consult.Track
