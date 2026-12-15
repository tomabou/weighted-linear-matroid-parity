import WordGaugeDeckControl
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

def room (T:TensorBlocks.Table) (u:Input F P):=directory T u.n+32*physical u.n
def block (T:TensorBlocks.Table) (u:Input F P):=directory T u.n+40*physical u.n
def peak (T:TensorBlocks.Table) (u:Input F P):=block T u+physical u.n+66
theorem dimensionRows (c:Cursor sc u):rowCount c=u.m+totalC c:=by
  have ok:=(WordRelative.Source.cycle c).1.restart.contact
  have a:=(PortChart.Exit.rackRows (src c).board).length_eq
  have b:=congrArg List.length ok.annotation.labels.rows
  have k:=ok.capital.basis.1
  change (rack (src c).board).rows.length=u.m+((src c).board.old++(src c).board.new).reverse.length
  simp only [Proposal.rows,Proposal.T,Proposal.newGates,ParityConnect.reserved,List.length_append,
    List.length_map,Input.rows,List.length_range,List.length_reverse,src] at a b k ⊢
  omega

structure Packed (ρ:Env b) (T:TensorBlocks.Table) (c:Cursor sc u):Prop extends Plan ρ c where
  count:atReg ρ .terms (physical u.n)
  grandAt:atReg ρ .width (grand u)
  visible:atReg ρ .seen 22
  budget:Small b (peak T u)
  actual:totalT c≤physical u.n

def rankE:=Expr.quot (.add (.add (.reg .width) (.reg .width)) (.mul (.reg .scale)
    (.quot (.reg .terms) (.reg .outer)))) (lit 3)
def addStride (e:Expr):=Expr.add (.reg .blk) (.mul (lit 4) e)
def midE:=addStride (.add rankE (.reg .tj))
def endE:=addStride (.reg .ti)

theorem Packed.row (a:Packed ρ T c) (lit64:atReg ρ .outer 64):
    Eval h ρ rankE u.m 17:=by
  have dim:=PortController.totalColumns u (WordRelative.Source.cycle c).1.restart.contact.phase.even
  have sm:span u≤physical u.n:=Nat.le_trans (show span u≤totalT c by
    unfold WordRAM.Native.Low32.Chrono.Tint.Archive.size;omega) a.actual
  have n:Eval h ρ (.quot (.reg .terms) (.reg .outer)) u.n 3:=.quot
    (var_read a.count) (var_read lit64) (by decide) (by unfold physical;omega)
    (nat_fits (a.count.small.down (by unfold physical;omega)))
  have e:=Eval.add (h:=h) (var_read a.grandAt) (var_read a.grandAt)
    (by have:=a.count.small;unfold Small at this;unfold Fits;omega)
  have d:=Eval.mul (var_read a.neg) n (by
    have:=a.count.small;unfold Small physical at this;unfold Fits;omega)
  refine .quot (.add e d ?_) (a.literal _ (by decide)) (by decide) ?_ (nat_fits (a.count.small.down ?_))
  all_goals unfold span at *
  all_goals first | omega | (have:=a.count.small;unfold Small at this;unfold Fits;omega)

theorem Packed.stride {t₀:Nat} (a:Packed ρ T c) (start:atReg ρ .blk (room T u))
    (val:Eval h ρ e d t₀) (small:d≤totalT c):
    Eval h ρ (addStride e) (room T u+4*d:Nat) (1+(9+t₀+1)+1):=by
  have f:Small b (room T u+4*d):=a.budget.down (by have:=a.actual;unfold room peak block;omega)
  have g:Small b (4*d):=f.down (by omega)
  have ev:=Eval.mul (a.literal 4 (by decide)) val (by simpa using nat_fits g)
  simp only [Int.natCast_add,Int.natCast_mul]
  exact Eval.add (var_read start) ev (by simpa using nat_fits f)


def placeStart:=Expr.add (.reg .old) (.mul (.add (lit 32) (lit 3)) (.reg .terms))
def forceCode (T:TensorBlocks.Table):List Code:=[
   .lit .outer 64,.lit .old (header T+8:Nat),.compute false .blk placeStart,
   .compute false .old (.add (.reg .blk) (.mul (lit 8) (.reg .terms))),
   .compute false .blocks midE, .compute false .width endE, .compute false .dig (.reg .ti)]

theorem Packed.offset (a:Packed ρ T c) (start:atReg ρ .old (header T+8:Nat)):
    Eval h ρ placeStart (room T u) 77:=by
  have s:=a.budget
  unfold Small peak block directory physical at s
  have v:=Eval.add (h:=h) (a.literal 32 (by decide)) (a.literal 3 (by decide)) (a.fits (by decide))
  have q:=Eval.mul v (var_read a.count) (by unfold Fits physical;omega)
  have t:=Eval.add (var_read start) q (by unfold Fits physical;omega)
  rw [show ((header T+8:Nat):Int)+(32+3)*↑(physical u.n)=room T u by unfold room directory physical;omega] at t
  exact t

theorem Packed.offset₂ (a:Packed ρ T c) (start:atReg ρ .blk (room T u)):
    Eval h ρ (.add (.reg .blk) (.mul (lit 8) (.reg .terms))) (block T u) 21:=by
  have s:=a.budget
  unfold Small peak block at s
  have q:=Eval.mul (h:=h) (a.literal 8 (by decide)) (var_read a.count) (by unfold Fits;omega)
  have t:=Eval.add (var_read start) q (by unfold Fits room;omega)
  rw [show (room T u:Int)+8*↑(physical u.n)=block T u by unfold room block;omega] at t
  exact t

theorem rowBound (c:Cursor sc u):rowCount c≤totalT c:=by
  rw [dimensionRows]
  change u.m+totalC c≤span u+2*totalC c
  unfold span;omega

theorem Packed.position (a:Packed ρ T c) (start:atReg ρ .blk (room T u)) (lit64:atReg ρ .outer 64):
    Eval h ρ midE (boundary c (room T u)) 31:=by
  have eq:((u.m:Int)+(totalC c:Int))=(rowCount c:Int):=by rw [dimensionRows,Int.natCast_add]
  have s:=a.size.small.down (rowBound c)
  have ev:=Eval.add (h:=h) (a.row lit64) (var_read a.cuts) (by rw [eq];exact nat_fits s)
  rw [eq] at ev
  exact a.stride start ev (rowBound c)


theorem force (loc:Site prog b n (forceCode T)) (a:Packed file.env T c):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+7))) 155 ∧
      Boot Y.env c (room T u) (block T u) ∧ Plan Y.env c ∧ Y.main=file.main ∧ Y.aux=file.aux:=by
  have cap (i:Nat) (mi:i<7):Small b (n+i):=loc.cap.down (by change n+i≤n+7;omega)
  have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have l:37≤room T u:=by unfold room directory;omega
  have bound:finish c (room T u)≤block T u:=by have:=a.actual;unfold finish room block;omega
  have st:=a.budget
  have sf:Small b (finish c (room T u)):=st.down (by unfold peak;omega)
  have mid:boundary c (room T u)≤finish c (room T u):=by
    have :=rowBound c;unfold boundary finish;omega
  have sr:Small b (room T u):=sf.down (by unfold finish;omega)
  have sh:Small b (header T+8):=sr.down (by unfold room directory;omega)
  have sb:Small b (block T u):=st.down (by unfold peak;omega)
  let A:=save file .outer 64
  let E:=save A .old (header T+8:Nat)
  let J:=save E .blk (room T u)
  let L:=save J .old (block T u)
  let P₁:=save L .blocks (boundary c (room T u))
  let P₂:=save P₁ .width (finish c (room T u))
  let Y:=save P₂ .dig (totalT c)
  have f₁:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.outer)
    (cap 0 (by decide)) (loc.line 0 (by change 0<7;decide)) (z:=64) (a.space.down (by decide))
  have f₂:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.old)
    (cap 1 (by decide)) (loc.line 1 (by change 1<7;decide)) (nat_fits sh)
  have e:Packed E.env T c:=⟨⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩,a.count,a.grandAt,a.visible,st,a.actual⟩
  have f₃:=compute (C:=codec) (I:=I) (σ:=σ) (H:=E) (dst:=.blk)
    (cap 2 (by decide)) (loc.line 2 (by change 2<7;decide)) (e.offset (ownEnv A .old (nat_fits sh))) (nat_fits sr)
  have v:Packed J.env T c:=⟨⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩,a.count,a.grandAt,a.visible,st,a.actual⟩
  have beg:atReg J.env .blk (room T u):=ownEnv E .blk (nat_fits sr)
  have f₄:=compute (C:=codec) (I:=I) (σ:=σ) (H:=J) (dst:=.old)
    (cap 3 (by decide)) (loc.line 3 (by change 3<7;decide)) (v.offset₂ beg) (nat_fits sb)
  have lq:Packed L.env T c:=⟨⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩,a.count,a.grandAt,a.visible,st,a.actual⟩
  have f₅:=compute (C:=codec) (I:=I) (σ:=σ) (H:=L) (dst:=.blocks)
    (cap 4 (by decide)) (loc.line 4 (by change 4<7;decide))
    (lq.position beg (ownEnv file .outer (a.space.down (by decide)))) (nat_fits (sf.down mid))
  have q:Packed P₁.env T c:=⟨⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩,a.count,a.grandAt,a.visible,st,a.actual⟩
  have f₆:=compute (C:=codec) (I:=I) (σ:=σ) (H:=P₁) (dst:=.width)
    (cap 5 (by decide)) (loc.line 5 (by change 5<7;decide))
    (q.stride beg (var_read q.size) (Nat.le_refl _)) (nat_fits sf)
  have f₇:=compute (C:=codec) (I:=I) (σ:=σ) (H:=P₂) (dst:=.dig)
    (cap 6 (by decide)) (loc.line 6 (by change 6<7;decide))
    (var_read (show atReg P₂.env .ti (totalT c) from a.size)) (nat_fits a.size.small)
  have y:Plan Y.env c:=⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩
  have wg:Small b (totalT c+totalC c):=st.down (by
    have :=a.actual;have k:totalC c≤totalT c:=by change totalC c≤span u+2*totalC c;omega
    unfold peak block;omega)
  exact ⟨Y,.more f₁ (.more f₂ (.more f₃ (.more f₄ (.more f₅ (.more f₆ (.one f₇)))))),
    ⟨⟨y.toConst,a.count,ownEnv J .old (nat_fits sb),by unfold finish at bound;omega,
      st.down (by unfold peak;omega)⟩,beg,ownEnv L .blocks (nat_fits (sf.down mid)),
      ownEnv P₁ .width (nat_fits sf),ownEnv P₂ .dig (nat_fits a.size.small),a.visible,l,bound,mid,wg⟩,
      y,rfl,rfl⟩

#print axioms force
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
