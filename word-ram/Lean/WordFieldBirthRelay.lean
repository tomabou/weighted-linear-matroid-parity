import WordFieldBirthTip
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



namespace Bias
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

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

open Low32.Chrono (Index)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)

theorem Relay.provide (rel:Relay old H D) (en:Enabled T sc u old)
    (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (src:Ledger H sc u old V M dec m [])
    (tr:Debit rd G a E bill)
    (focus:Focused sc u a V M dec m d) (cover:WordRoll.Covers dec (grand u))
    (book:Archive H.main old (capacityN u.n)) (layout:Layout H z old base d tag ctr)
    (track:tracks H.main 0 (capacityN u.n) (number a.line.desk)) (model:Model H.main (capacityN u.n) a.line.desk)
    (up:m≤n) (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (c:Small b 66) (space:Small b (capacityN u.n)):
    Provider D sc u old a V' M' dec n:=by
  have oldRows:=src.frame rd (Nat.le_refl m) (V':=V) (M':=M) (D:=D) (fun _ _=>⟨rfl,rfl⟩)
    (fun i mi j l=>rel.old i mi j (by omega))
  have fresh:Focused sc u a V' M' dec n d:=by
    refine ⟨Nat.lt_of_lt_of_le focus.live up,?_⟩
    rw [(ext d focus.live).1,(ext d focus.live).2];exact focus.value
  have row (j i:Nat) (l:j≤18) (m:i<capacityN u.n):
      get D.main .gram 28 j i=get H.main .gram 28 j i:=
    rel.general _ (c.down (by decide)) _ (c.down (by omega)) _ (space.down (by omega)) (by omega)
  have cur (j i:Nat) (l:j≤18) (m:i<capacityN u.n):
      get D.main .gram 8 j i=get H.main .gram 8 j i:=
    rel.general _ (c.down (by decide)) _ (c.down (by omega)) _ (space.down (by omega)) (by omega)
  have high:=(Packed.high en.legal en.reached).2
  refine provider en a₀ st bank record (fun _ p=>(oldRows.send _ p (by simp)).1)
    tr fresh cover ?_ ?_ ?_ ?_ up ext c space
  · exact ⟨fun _ h=>(row 15 _ (by decide) (high _ h)).trans (book.plus _ h),
      fun _ h=>(row 16 _ (by decide) (high _ h)).trans (book.idle _ h),
      fun _ h=>(row 18 _ (by decide) (high _ h)).trans (book.mark _ h),
      fun _ h _ p eq=>(row 4 _ (by decide) (high _ h)).trans (book.prev _ h _ p eq)⟩
  · exact ⟨(rel.general _ (c.down (by decide)) 0 small_zero 3 (c.down (by decide)) (by decide)).trans layout.anchor,
      (rel.general _ (c.down (by decide)) 0 small_zero 1 (c.down (by decide)) (by decide)).trans layout.focus,
      fun _ mi p=>(rel.old _ mi _ (by decide)).trans (layout.price _ mi p),
      fun _ mi p mk=>(rel.old _ mi _ (by decide)).trans (layout.paired _ mi p mk),
      fun _ mi mk=>(rel.old _ mi _ (by decide)).trans (layout.tip _ mi mk)⟩
  · exact fun i l=>(cur 0 i (by decide) l).trans (track i l)
  obtain ⟨v,s,p⟩:=model
  refine ⟨v,?_,p⟩
  intro i l
  exact ⟨(cur 15 i (by decide) l).trans (s i l).1,(cur 17 i (by decide) l).trans (s i l).2.1,
    (cur 16 i (by decide) l).trans (s i l).2.2⟩

#print axioms Relay.provide
end Rise
end Account
end Bias
end WordRAM.Native
