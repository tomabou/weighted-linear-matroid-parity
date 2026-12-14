import BoardChronicleDoor
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}


structure Redrawn (x y:Ctrl F P) (T N:Nat) : Prop where
  keep : ∀l,l<11 ∨ 17<l → l<owner T N 0 ∨ limit T N≤l → y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Redrawn.refl (x:Ctrl F P) (T N:Nat) : Redrawn x x T N :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem rewire (low:26<T) (d:Directory T N x book) (read:x.index 22=i)
    (fit:i<N) (h:Gate x y T N (book.g.block i))
    (q:Trail y z T N N i (book.entry i)) :
    Redrawn x z T N ∧ Directory T N z (book.reorient i) := by
  have top:=d.slots.bounded i fit
  have f:Redrawn x z T N:=by
    refine ⟨?_,q.field.trans h.field,q.val.trans h.val,q.res.trans h.res⟩
    intro l ls lr
    unfold owner limit at lr
    rw [q.keep _ (by omega) (by intro j jl;unfold owner;omega)]
    exact h.keep _ ls (by unfold owner;omega)
  refine ⟨f,⟨d.slots.bounded,?_,?_⟩,?_,?_,?_⟩
  · intro j hj
    rw [f.keep _ (by unfold slot;omega) (.inl (by unfold owner slot;omega))]
    exact d.slots.addr _ hj
  · intro j hj
    rw [f.keep _ (by unfold slot;omega) (.inl (by unfold owner slot;omega))]
    exact d.slots.name _ hj
  · intro k hk
    rw [q.past _ hk]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega),d.links.prev _ hk]
    exact relayPointer low _
  · intro k hk
    rw [q.keep _ (by unfold owner;omega) (by intro j _;unfold owner;omega)]
    by_cases eq:k=book.g.block i
    · subst k;rw [h.saved,read];simp [Book.reorient]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega),d.links.gate _ hk]
    simp [Book.reorient,eq]
  intro k hk
  rw [q.keep _ (by unfold owner;omega) (by intro j _;unfold owner;omega)]
  rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)]
  exact d.links.name _ hk

def redraw := lead ;;ₚ block lock ;;ₚ relay

theorem redrawRun (sc:Scalars P) (u:Input F P) (low:26<T)
    (d:Directory T N x book) (base:x.index 12=T) (dim:x.index 1=N)
    (read:x.index 22=i) (entry:x.index 24=book.entry i) (fit:i<N) (space:book.entry i<N) :
    ∃y,Runs sc u redraw x y (27*N+16) ∧ Redrawn x y T N ∧
      Directory T N y (book.reorient i) := by
  obtain ⟨a,p,quiet,o,left,right⟩:=leadRun sc u base dim read entry fit space
  have di:Directory T N a book:=d.copy fun _ m _=>quiet.same _ (by omega)
  obtain ⟨b,l,start,h⟩:=lockRun sc u low ((quiet.same 1 (by decide)).trans dim) o left right
    (di.slots.addr _ fit)
  obtain ⟨y,f,q⟩:=relayRun sc u low start
  obtain ⟨w,out⟩:=rewire low di ((quiet.same 22 (by decide)).trans read) fit h q
  exact ⟨y,(p.seq (l.seq f)).mono (by omega),
    ⟨fun _ c m=>(w.keep _ c m).trans (quiet.same _ c),
      w.field.trans quiet.field,w.val.trans quiet.val,w.res.trans quiet.res⟩,out⟩

theorem Redrawn.reg (h:Redrawn x y T N) (low:26<T) (a:17<i) (b:i≤26) :
    y.index i=x.index i:=h.keep _ (.inr a) (.inl (by unfold owner;omega))

theorem Redrawn.prepared (h:Redrawn x y T N) (low:26<T) (q:Prepared x e) :
    Prepared y e :=
  ⟨⟨(h.reg low (by decide:17<22) (by decide)).trans q.labels.1,
      (h.reg low (by decide:17<23) (by decide)).trans q.labels.2,
      (h.reg low (by decide:17<24) (by decide)).trans q.labels.3⟩,
    (h.reg low (by decide:17<18) (by decide)).trans q.rev,
    (h.reg low (by decide:17<19) (by decide)).trans q.one⟩

theorem Redrawn.tagged (h:Redrawn x y T N) (low:26<T) (sign:Tagged T N x mark) :
    Tagged T N y mark := by
  intro k l
  rw [h.keep _ (by unfold bank;omega) (.inr (by unfold bank limit;omega))]
  exact sign k l


#print axioms redrawRun
#print axioms Redrawn.prepared
#print axioms Redrawn.tagged
end PortUnary
