import WordClockHeapSeed
import WordClockCall
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}

structure PointAt (a:Recipe .rect (2*k) (4*k+1)) (b pc gate done retPc miss:Nat) (prog:List Code):Prop where
  route:Prepared b pc done gate prog
  site:Site prog (StencilRawRead.cmd a.tab) (gate+16) retPc
  test:Lines b retPc [.ordinary (.iszero (.reg 1) miss)] prog
  low:Small b miss

open StencilPort (header)
theorem readFixed
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X)
    (hi:X.ix 20<physical u.n) (hj:X.ix 21<physical u.n) :
    ∃Y, StencilCode.Runs (StencilRawRead.cmd a.tab) X Y (StencilRawRead.cost a.tab (width u.n)) ∧
      Y.mem 1=FiveStore.eval S (X.ix 20) (X.ix 21) ∧
      Buffer a.tab S (physical u.n) (width u.n) D₀ Y ∧
      Frame a.tab (physical u.n) D₀ X Y ∧
      (∀i,27≤i→Y.ix i=X.ix i) := by
  obtain ⟨y,g,r,l,d⟩:=StencilRawRead.run buf.directory buf.live (span u.n).2 hi hj
  have := StencilQuiet.low a.tab
  have := buf.live.rptr
  have := buf.ptr
  have := StencilBufferIO.floor a.tab
  exact ⟨y,g,r.read,⟨l,d,by rw [r.fixed _ (by omega)];exact buf.ptr,buf.small⟩,
    ⟨Nat.le_of_eq (r.fixed _ (by omega)).symm,fun _ lo _ => r.stable _ (by omega),
    ⟨r.fixed _ (by omega),r.fixed _ (by omega)⟩,fun _ h _ => r.fixed _ (by omega),
    Nat.le_of_eq (r.fixed _ (by omega)).symm⟩,fun _ _=>r.fixed _ (by omega)⟩

theorem continued (sc:Scalars P) (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (site:Site prog (StencilRawRead.cmd a.tab) pc retPc)
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X)
    (hi:X.ix 20<physical u.n) (hj:X.ix 21<physical u.n)
    (pre:Start prog u (pack B X pc) n)
    (space:Small b (n+StencilRawRead.cost a.tab (width u.n))) :
    ∃ Y p, Run C (env C u weights) prog (state C H (pack B X pc))
      (.step (state C H (pack B Y retPc))) p ∧ p≤inspect a u.n ∧
      Buffer a.tab S (physical u.n) (width u.n) D₀ Y ∧
      Frame a.tab (physical u.n) D₀ X Y ∧
      Y.mem 1=FiveStore.eval S (X.ix 20) (X.ix 21) ∧
      (∀i,27≤i→Y.ix i=X.ix i) ∧ Start prog u (pack B Y pc) (n+StencilRawRead.cost a.tab (width u.n)) := by
  obtain ⟨front,back,rfl,rfl⟩:=site
  obtain ⟨Y,h,e,v,z,high⟩:=readFixed buf hi hj
  obtain ⟨i,g,post,exec⟩:=WordRAM.FieldCPU.run sc C H weights front back retPc h pre space
  refine ⟨Y,i+1,exec,Nat.add_le_add_right g _,v,z,e,high,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Nat.le_trans pre.moves.1 (Nat.le_add_right _ _)
  · exact fun j=>Nat.le_trans (post.moves.2 j) (Nat.add_le_add_left g _)
  · exact Nat.le_trans pre.prog (Nat.le_add_right _ _)
  · exact Nat.le_trans pre.rows (Nat.le_add_right _ _)
  · exact Nat.le_trans pre.pairs (Nat.le_add_right _ _)
  exact Nat.le_trans pre.columns (Nat.le_add_right _ _)

def Answer (C:Codec F f) (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P)
    (S:FiveStore.Store F) (B:Ctrl F P) (X:Tape F)
    (x:Sheet F P) (g:Key) (H:File b) (D₀ retPc miss:Nat) (prog:List Code) (pc n:Nat) (m:Machine b f) :=
  ∃ Y, Buffer a.tab S (physical u.n) (width u.n) D₀ Y ∧
    Frame a.tab (physical u.n) D₀ X Y ∧
    Y.mem 1=FiveScan.lookup (task x) g ∧
    (∀i,27≤i→Y.ix i=X.ix i) ∧ Start prog u (pack B Y pc) (n+StencilRawRead.cost a.tab (width u.n)) ∧
    m=state C H (pack B Y (if FiveScan.lookup (task x) g=0 then miss else retPc+1))

theorem address (x:Sheet F P) (i j:Nat) :
    oriented x.line.desk (i,j)=FiveScan.lookup (task x) (i,j):=by
  simp only [oriented,FiveScan.lookup,task,Desk.task,decide_eq_true_eq]

theorem readPoint (sc:Scalars P) (L:PointAt a b pc gate done retPc miss prog)
    (atPc:σ.pc.val=pc) (pos:index σ 15=base) (hit:index σ base=p+1)
    (zero:index σ 2=0) (eight:index σ 8=0)
    (parked:Parked C B X a.tab (physical u.n) D₀ n σ)
    (cell:Cell σ n p x.line name i j X)
    (start:Start prog u (pack B X (gate+16)) n)
    (room:Small b (n+StencilRawRead.cost a.tab (width u.n)))
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X)
    (data:WordField.Model x.line name top S) (fit:top≤physical u.n)
    (listed:Listed (task x) (i,j)) :
    Part a C u weights prog S ⟨σ,H⟩
      (Answer C a u S B (visible X σ) x (i,j) H D₀ retPc miss prog (gate+16) n) 1 25 := by
  obtain ⟨τ,d,path,posT,view,left,right,fee⟩:=call (C:=C) (I:=env C u weights) (H:=H)
    L.route atPc pos hit zero eight parked cell
  obtain ⟨pre,stored⟩:=parked.register start buf
  obtain ⟨eq,valid,v,fm⟩:=reloaded view L.route.small posT pre stored
  obtain ⟨hi,hj,answer⟩:=orientedCell data fit listed.left listed.right
  have r':(reload (visible X σ) τ).ix 20=first x.line name i j:=left
  have c':(reload (visible X σ) τ).ix 21=second x.line name i j:=right
  rw [←r'] at hi answer
  rw [←c'] at hj answer
  have init:state C H (pack B (reload (visible X σ) τ) (gate+16))=⟨τ,H⟩:=by
    unfold state;rw [eq]
  rw [←init] at path
  obtain ⟨Y,p,exec,cost,ready,kept,read,high,next⟩:=continued sc C H weights L.site v hi hj valid room
  have check:=testCell (C:=C) (x:=B) (u:=u) (weights:=weights) (H:=H)
    Y L.route.small L.test (read.trans answer)
  refine ⟨_,_,path.append (exec.append (.one check)),
    ⟨Y,ready,fm.trans kept,(read.trans answer).trans (address x i j),(fun i low=>by rw [high i low];simp [reload,Nat.not_lt_of_ge low]),next,?_⟩,?_⟩
  · rw [exitPC,Native.Probe.test,address]
    by_cases h:FiveScan.lookup (task x) (i,j)=0
    · simp [h]
    simp [h]
  rw [Nat.one_mul];omega

#print axioms continued
#print axioms readPoint
end Repair
end WordRAM.FieldCPU
