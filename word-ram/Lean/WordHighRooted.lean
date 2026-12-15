import WordHighCross
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}


variable {Q:Inv b} {work:Nat→Bool} {L:Nat}



variable {start slot:Nat} {h₁:Mem b} {Y:Target} {V₀:Store} {M₀:Nat→Int}

variable {base:Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
open Centers (Bank Archived Offset)

open WordBootWeightInit (litAt)
variable {begin_:Bool} {tag ctr:Nat→Nat}

open PortBill (physical)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (History Standing digits)
open FieldCPU.Gift.Restore (highWidth highRows Pads Registers)
open Low32.Salary.Roster.Journal (Placed)
open Low32.Chrono (Index)
open Low32.Chrono.Tint.Marker (Stored)
open Virtual.Feed (actualCurrent validDigits)
open Reentry (ReadyFile)
variable {headerIx:Nat}


open Consult.Track.Flow (arc target stays)
open Consult.Track.Flow.Grow (stillIdle)
open Bias.Account (Ledger)
open Bias.Account.Seeds (Kept)
open WordOrbit.Raw (Stable LowBank)
open Virtual.Feed (stand)
variable {z:Sheet F P} {u₁:PortLedger.Record}

/-- Exact historical planes, including inactive slots. The physical test for
an old bud must be false for non-buds, even if they have become live recently. -/
def ArchiveFrame (H D:File b):Prop:=
  ∀k,k=0 ∨ k=3 ∨ k=4→∀i,get D.main .gram 13 i k=get H.main .gram 13 i k

theorem ArchiveFrame.refl (H:File b):ArchiveFrame H H:=fun _ _ _=>rfl
theorem ArchiveFrame.trans (a:ArchiveFrame H D) (b:ArchiveFrame D J):ArchiveFrame H J:=
  fun k p i=>(b k p i).trans (a k p i)
theorem ArchiveFrame.alias (fr:Virtual.Feed.keep H.main D.main) (sm:Small b 66):ArchiveFrame H D:=
  fun _ _ _=>fr 13 (sm.down (by decide)) (by decide) _ _
theorem ArchiveFrame.kept (f:Kept H D) (sm:Small b 66):ArchiveFrame H D:=by
  intro k hk i
  have q:=f 13 (sm.down (by decide)) (idx b i).val (idx b i).isLt k (sm.down (by omega)) (by omega)
  unfold get at q
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at q

theorem ArchiveFrame.archived (f:ArchiveFrame H D)
    (book:Archived H.main z base N):Archived D.main z base N:=
  ⟨(f _ (by decide) _).trans book.anchor,fun i mi=>(f _ (by decide) _).trans (book.whereAt i mi)⟩

theorem ArchiveFrame.fixed (f:ArchiveFrame H D)
    (e:Intact V M m V' M') (le:m≤n) (a:Fixed sc u z old buf V M dec m base H.main):
    Fixed sc u z old buf V' M' dec n base D.main:=by
  have t:labelAtRow D.main 0=labelAtRow H.main 0:=by
    funext i;rw [labelAtRow,labelAtRow,f 0 (by decide)]
  have g:labelAtRow D.main 3=labelAtRow H.main 3:=by
    funext i;rw [labelAtRow,labelAtRow,f 3 (by decide)]
  unfold Fixed
  rw [t,g]
  refine ⟨⟨a.1.fixed.keep e le,fun i mi p=>e.label le (a.1.raw i mi p),
    fun i mi p k mk eq=>(a.1.group i mi p k mk eq).keep e le⟩,?_,?_⟩
  · intro i mi sl;rw [f 0 (by decide)];exact a.2.1 i mi sl
  intro i mi sl k;rw [f 3 (by decide)];exact a.2.2 i mi sl k

def Rooted (T:TensorBlocks.Table) (sc:Scalars P) (u:Input F P) (s:Sheet F P)
    (V:Store) (M:Nat→Int) (m:Nat) (H:File b):Prop:=
  ∃z buf base,Enabled T sc u z ∧ Stable z.book s ∧ LowBank sc (grand u) z.book buf ∧
    0<base ∧ Fixed sc u z s buf V M (digits u) m base H.main ∧
    Archived H.main z base (physical u.n+1)

theorem Rooted.seed (en:Enabled T sc u a)
    (bank:LowBank sc (grand u) a.book buf) (pos:0<base)
    (fix:Fixed sc u a a buf V M (digits u) m base H.main)
    (arch:Archived H.main a base (physical u.n+1)):
    Rooted T sc u a V M m H:=
  ⟨a,buf,base,en,⟨Raw.start _ _,fun _ _ _ _ _=>rfl⟩,bank,pos,fix,arch⟩

theorem Rooted.standing (r:Rooted T sc u a V M m H) (en:Enabled T sc u a)
    (log:Ledger H sc u a V M (digits u) m [])
    (focus:Focused sc u a V M (digits u) m d) (mark:get H.main .gram 13 0 1=d):
    Standing H sc u a V M m d:=by
  obtain ⟨z,buf,base,en₀,st,bank,_,fix,arch⟩:=r
  exact stand en en₀.reached.authorized.1 st bank fix arch log focus mark

theorem Rooted.move (r:Rooted T sc u a V M m H) (f:ArchiveFrame H D)
    (e:Intact V M m V' M') (le:m≤n): Rooted T sc u a V' M' n D:=by
  obtain ⟨z,buf,base,en,st,bank,pos,fix,arch⟩:=r
  exact ⟨z,buf,base,en,st,bank,pos,f.fixed e le fix,f.archived arch⟩

theorem Rooted.carry (r:Rooted T sc u a V M m H) (f:ArchiveFrame H D):
    Rooted T sc u a V M m D:=r.move f (fun _ _=>⟨rfl,rfl⟩) (Nat.le_refl m)

theorem Rooted.direct (r:Rooted T sc u a V M m H)
    (meet:a.line.desk.meet=some (i,j)) (no:arc a.line i j≠.fuse)
    (tr:Debit ok G (Consult.Track.Flow.target a i j) E .edit) (f:ArchiveFrame H D)
    (e:Intact V M m V' M') (le:m≤n):
    Rooted T sc u (Consult.Track.Flow.target a i j) V' M' n D:=by
  have stay:=stays meet no
  obtain ⟨z,buf,base,en,st,bank,pos,fix,arch⟩:=r.move f e le
  have prev:∀l∈axes (Consult.Track.Flow.target a i j),l∈axes a:=by rw [stay.axesEq];exact fun _ mi=>mi
  refine ⟨z,buf,base,en,st.advanceStep tr,bank,pos,⟨⟨fix.1.fixed,?_,?_⟩,?_,?_⟩,arch⟩
  · intro l ml raw;rw [stay.book];exact fix.1.raw l (prev l ml) (stillIdle no raw)
  · intro l ml raw k mk eq;rw [stay.book]
    exact fix.1.group l (prev l ml) (stillIdle no raw) k mk eq
  · exact fun l ml raw=>fix.2.1 l (prev l ml) (stillIdle no raw)
  exact fun l ml raw=>fix.2.2 l (prev l ml) (stillIdle no raw)

#print axioms Rooted.direct
#print axioms Rooted.seed
#print axioms Rooted.standing
end Cycle
end Bias.Pay
end WordRAM.Native
