import WordGiftPress
import WordGiftBurst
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


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Press
open Pane (address)
open StencilCode
variable {W : Tape F}

def attachBoth:=Cmd.seq stamp strip

structure Specs (s:Sheet F P) (r D N top : Nat) (X:Tape F) : Prop where
  topAt : X.ix 16=top
  point : X.ix 17=D+15*N+s.line.desk.shelf.B.length
  endAt : X.ix 18=D+15*N+s.line.desk.shelf.axes.length
  nextAt : X.ix 19=D+15*N+(s.line.desk.shelf.rows.length+1+s.line.desk.shelf.N.length)
  fresh : X.ix 20=address D N top
  left : X.ix 21=Pane.key D N (row s.line r)
  right : X.ix 22=Pane.key D N (col s.line r)

theorem reserve (ch : Charge s i j r name top N D₁ E₅) (a : arc s.line i j=.fuse)
    (scope:∀y∈(s.line.joining i j).desk.shelf.axes,y<N)
    (size:(s.line.joining i j).desk.shelf.axes.length≤N):
    row s.line r<N ∧ col s.line r<N ∧ s.line.desk.shelf.axes.length+2≤N ∧
    (∀y∈s.line.desk.shelf.axes,y<N ∧ y≠row s.line r ∧ y≠col s.line r):=by
  have x:=nested s i j r a ch.stem
  obtain ⟨u,v⟩:=shapes a ch.stem
  refine ⟨scope _ ((x.1 _).mpr (.inr (.inl rfl))),scope _ ((x.1 _).mpr (.inr (.inr rfl))),
    ?_,fun y m=>⟨scope _ ((x.1 _).mpr (.inl m)),?_⟩⟩
  · rw [Shelf.axes,u,v] at size
    simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,List.length_cons] at size ⊢
    omega
  have g:=s.line.desk.fresh (cell s.line i j)
  have x:s.line.desk.vacant∉s.line.desk.shelf.axes:=g.1
  have z:s.line.desk.vacant+1∉s.line.desk.shelf.axes:=g.2.1
  by_cases q:r∈s.line.desk.shelf.rows <;>simp only [row,col,q,ite_true,ite_false] <;> grind


theorem stampAll (ch : Charge s i j r name top N D₁ E₅) (a : arc s.line i j=.fuse)
    (scope:∀y∈(s.line.joining i j).desk.shelf.axes,y<N)
    (size:(s.line.joining i j).desk.shelf.axes.length≤N)
    (dir : Directory b n D N X s.line name) (idx₀ : Indexed s.line name top)
    (p : Burst.Painted X W D N s.line name (event s.line i j r) (aim s i j))
    (reg : Specs s r D N top W) (goal : W.ix 14=aim s i j):
    ∃Z,Runs attachBoth W Z (35+12*N) ∧ Z.mem=W.mem ∧
      Directory b n D N Z (s.line.joining i j) (next s i j name top) ∧
      ∀q,(q<10 ∨ 14≤q)→(q<D+11*N∨D+16*N≤q)→Z.ix q=W.ix q:=by
  obtain ⟨u₁,v₁,len,old⟩:=reserve ch a scope size
  let u:=row s.line r
  let v:=col s.line r
  have lo:=dir.lo
  have st:=ch.space
  have ne:u≠v:=by by_cases m:r∈s.line.desk.shelf.rows <;>simp [u,v,row,col,m]
  obtain ⟨Y,run,mem,stamp₀⟩:=pair (X:=W) (d:=address D N top)
    (i:=Pane.key D N u) (j:=Pane.key D N v)
    (by unfold address;omega) (by unfold address Pane.key;omega)
    (by unfold address Pane.key;omega) (by unfold Pane.key;omega)
    reg.fresh reg.left reg.right reg.topAt goal
  have save (q:Nat)(z:14≤q)(y:q≤22):Y.ix q=W.ix q:=
    stamp₀.kept q (.inr z) (by unfold address;omega) (by unfold Pane.key;omega) (by unfold Pane.key;omega)
  let A:=s.line.desk.shelf
  let m:=A.axes.length
  let i₁:=A.B.length
  let i₂:=A.rows.length+1+A.N.length
  have h₁:i₁≤m:=by simp only [i₁,m,Shelf.axes,Shelf.rows,List.length_append];omega
  have h₂:i₂≤m+1:=by simp only [i₂,m,Shelf.axes,Shelf.cols,List.length_append];omega
  obtain ⟨Y',Z,go,mem',w₁,w₂,keep⟩:=slideBoth (d:=D+15*N) (by omega) h₁ h₂
    ((save _ (by decide) (by decide)).trans reg.point)
    ((save _ (by decide) (by decide)).trans reg.endAt)
    ((save _ (by decide) (by decide)).trans reg.nextAt)
    ((save _ (by decide) (by decide)).trans reg.fresh)
  change m+2≤N at len
  have untouched (q:Nat)(hq:D+11*N≤q)(sz:q<D+15*N):Z.ix q=Y.ix q:=
    keep _ (by omega) (.inl sz)
  have oldList (k:Nat) (hk:k<m):Y.ix (D+15*N+k)=X.ix (D+15*N+k):=by
    rw [stamp₀.kept _ (by omega) (by unfold address;omega)
      (by unfold Pane.key u;omega) (by unfold Pane.key v;omega)]
    exact p.fixed _ (by unfold Burst.retain;omega) (by omega)
  have w₁' : Move X Y' (D+15*N) m i₁ (address D N top):=
    ⟨w₁.put,fun k h=>(w₁.before k h).trans (oldList k (by omega)),
      fun k b l=>(w₁.after k b l).trans (oldList k l)⟩
  have w₂' : Move Y' Z (D+15*N) (m+1) i₂ (address D N (top+1)):=by
    rw [show address D N (top+1)=address D N top+3 by unfold address;omega]
    exact w₂
  have ready:=twice a ch.stem dir Y' w₁' w₂'
  refine ⟨Z,(run.seq go).mono (by omega),mem'.trans mem,sheets ch a dir ?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,ready⟩
    · intro y hy
      have sm:=idx₀.lt _ hy
      obtain ⟨l,f,g⟩:=old y hy
      have after (q:Nat)(h₀:D+11*N≤q)(z:q<address D N top):Z.ix q=W.ix q:=
        (untouched _ h₀ (by unfold address at z;omega)).trans
          (stamp₀.kept _ (by omega) (.inl z)
            (by unfold address at z;unfold Pane.key;omega) (by unfold address at z;unfold Pane.key;omega))
      have pr:Z.ix (Pane.key D N y)=W.ix (Pane.key D N y):=by
        rw [untouched _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)]
        exact stamp₀.kept _ (by unfold Pane.key;omega) (by unfold Pane.key address;omega)
          (by unfold Pane.key u;omega) (by unfold Pane.key v;omega)
      refine ⟨(after _ (by unfold address;omega) (by unfold address;omega)).trans (p.block _ hy),
        (after _ (by unfold address;omega) (by unfold address;omega)).trans (p.free _ (by omega)).1,
        (after _ (by unfold address;omega) (by unfold address;omega)).trans (p.free _ (by omega)).2,
        pr.trans (p.fixed _ (by unfold Burst.retain Pane.key;omega) (by unfold Pane.key;omega))⟩
    · intro z l r₀ r₁ _
      rw [untouched _ (by unfold address;omega) (by unfold address;omega)]
      exact (stamp₀.kept _ (by unfold address;omega) (by unfold address;omega)
        (by unfold address Pane.key;omega) (by unfold address Pane.key;omega)).trans (p.free _ l).2
    · intro z l
      have h:=stamp₀.headers z l
      dsimp only
      rw [untouched _ (by unfold address;omega) (by unfold address;omega),
          untouched _ (by unfold address;omega) (by unfold address;omega),
          untouched _ (by unfold address;omega) (by unfold address;omega)]
      rw [show address D N (top+z)=address D N top+3*z by unfold address;omega]
      exact h
    · exact (untouched _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)).trans stamp₀.first
    exact (untouched _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)).trans
      (stamp₀.second.trans (by unfold address;omega))
  intro k y l
  exact (keep _ y (by omega)).trans (stamp₀.kept _ y (by unfold address;omega)
    (by unfold Pane.key u;omega) (by unfold Pane.key v;omega))

#print axioms stampAll

structure Inputs (s : Sheet F P) (i j r D N top : Nat) (X:Tape F) : Prop extends Specs s r D N top X where
  pos : X.ix 10=D+11*N
  stop : X.ix 11=D+14*N
  goal : X.ix 14=aim s i j

theorem beginBoth (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled T sc inp s)
    (ch : Charge s i j r name top N D₁ E₅) (a : arc s.line i j=.fuse)
    (scope:∀y∈(s.line.joining i j).desk.shelf.axes,y<N)
    (size:(s.line.joining i j).desk.shelf.axes.length≤N)
    (dir : Directory b n D N X s.line name) (idx₀ : Indexed s.line name top)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main N (event s.line i j r))
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (br : Inputs s i j r D N top X) (f : Const H.env) (m : atReg H.env .outer N)
    (loc : Lines b pc (Burst.cycle pc p) prog) (site : Site prog attachBoth p q)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer T S N w D X) (l : header T+1<D+11*N) (space : D+16*N≤X.ix (header T+1)) (hp : p≤n) (hq:q≤n)
    (room : Small b (n+(35+12*N))):
    ∃Z B t,Run C (env C inp weights) prog (state C H (pack x X pc))
      (.step (state C B (pack x Z q))) t ∧
      t≤37+N*(Tint.load Burst.matchArm+29) ∧ Burst.Protected H B ∧
      Directory b n D N Z (s.line.joining i j) (next s i j name top) ∧
      Start prog inp (pack x Z q) (n+t) ∧ Buffer T S N w D Z ∧
      ∀q,(q<10 ∨ 16≤q)→(q<D+11*N∨D+16*N≤q)→Z.ix q=X.ix q:=by
  have hi:=dir.hi
  have lo:=dir.lo
  have t:=ch.space
  obtain ⟨Y,B,u,run,fee,held,paint,start,buf'⟩:=Burst.active C (env C inp weights)
    loc v d dir rfl data (fun y h=>(idx₀.lt _ h).trans_le (by omega))
    br.pos br.stop br.goal (room.down (by omega)) f m st buf space hp
  have save (j:Nat) (low:14≤j) (safe:j≠15)(up:j≤22):Y.ix j=X.ix j:=
    paint.fixed j (by unfold Burst.retain;omega) (by omega)
  have reg : Specs s r D N top Y:=
    ⟨(save 16 (by decide) (by decide) (by decide)).trans br.topAt,
     (save 17 (by decide) (by decide) (by decide)).trans br.point,
     (save 18 (by decide) (by decide) (by decide)).trans br.endAt,
     (save 19 (by decide) (by decide) (by decide)).trans br.nextAt,
     (save 20 (by decide) (by decide) (by decide)).trans br.fresh,
     (save 21 (by decide) (by decide) (by decide)).trans br.left,
     (save 22 (by decide) (by decide) (by decide)).trans br.right⟩
  obtain ⟨Z,exec,field,new,keep⟩:=stampAll ch a scope size dir idx₀ paint reg
    ((save _ (by decide) (by decide) (by decide)).trans br.goal)
  obtain ⟨front,back,pr,ep⟩:=site
  rw [pr,ep] at start
  obtain ⟨j,sz,at₁,res⟩:=FieldCPU.run sc C B weights front back q exec start room
  rw [←pr,←ep] at res
  rw [←pr] at at₁
  have hw:=StencilQuiet.low T
  have h : Y.ix (header T+1)=X.ix (header T+1):=
    paint.fixed _ (by unfold Burst.retain;omega) (by omega)
  have post:Buffer T S N w D Z:=Arena.preserve buf' (fun k hk=>keep _ (by unfold pinned at hk;omega)
    (by unfold pinned at hk;omega)) field
  refine ⟨Z,B,_,run.append res,?_,held,new,Track.startAt at₁ (by omega) (by omega),post,?_⟩
  · rw [Nat.mul_add _ _ 29];rw [Nat.mul_add _ _ 17] at fee;omega
  intro k sk e;exact (keep _ (by omega) e).trans (paint.fixed _ (by unfold Burst.retain;omega) (by omega))

#print axioms beginBoth
end Press

end Fuse
end Flow
end WordRAM.Native.Consult.Track

