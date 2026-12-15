import WordFieldBirthLayout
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

theorem busyPair (st:Raw.Stable z.book old)
    (tr:Debit rd G a E bill) (mem:x.val∈Raw.birth old a) (awake:role old x.val≠.idle)
    (p:Packet sc u z old a x.val sender g)
    (active:get H.main .gram 13 (sender+1) 1=k)
    (room:∀i∈axes old,i<N) (size:Small b N) (cap:Small b m)
    (paid:Rows sc u a x V M dec m (if g then base+x.val else 0)
      (if g then base+oldTip z sender else 0) k d)
    (book:Archive H.main old N) (layout:Layout H z old base d tag ctr)
    (c:Const ρ) (ix:atReg ρ .old (x.val+1:Nat)):
    Reads H.main ρ aBusy ((if g then base+x.val else 0:Nat):Int) ∧
    Reads H.main ρ bBusy ((if g then base+oldTip z sender else 0:Nat):Int) ∧
    Reads H.main ρ cBusy k:=by
  have off:role old x.val≠.plus:=fun e=>
    (_root_.of_decide_eq_true (List.mem_filter.mp mem).2:x.val∉Raw.plus old) ((Raw.membership rd).mpr e)
  obtain ⟨e,tagged⟩:=markedTag rd off p.old book c ix
  have mi:=rd.state.mounted.st.armed.ready.live.live p.src
  have need (r:Reads H.main ρ src ((sender+1:Nat):Int)):Reads H.main ρ cBusy k:=by
    have v:=rowRead c (slot:=1) (by decide) r
    rw [active] at v;exact v
  cases g with
  | false=>
    obtain ⟨no,par⟩:=p.use
    rw [decide_eq_false (mt tagged.mp no)] at e
    have exposed:=(Raw.Birth.exposed tr x.property off).resolve_right (fun v=>no ⟨_,v.2.choose_spec.1,v.2.choose_spec.2.1⟩)
    obtain ⟨j,pos,same⟩:=rd.state.mounted.st.armed.ready.live.active _ (exposed.2.1.resolve_right awake)
    have f:=seeRead (H:=H) c (slot:=4) (by decide) (prior c (.reg ix))
    rw [book.prev _ p.old _ pos same,par,Option.getD_some] at f
    refine ⟨e.yes .zero,e.yes .zero,need (e.yes ?_)⟩
    have l:Small b (sender+1):=size.down (room _ mi)
    rw [Int.natCast_add]
    exact f.added (.reg c.one) (by rw [←Int.natCast_add];exact nat_fits l)
  | true=>
    have own:=p.use.1
    have up:=p.src
    rw [decide_eq_true (tagged.mpr ⟨_,own,up⟩)] at e
    have r:=shown c ix book p.old
    rw [boss,own,Option.getD_some] at r
    have v:=rowRead c (slot:=4) (by decide) r
    rw [layout.tip _ mi (pointer rd st own up),←Int.natCast_add] at v
    have l:base+x.val<m:=paid.good.1
    exact ⟨e.no (by decide) (readBase c ix layout.anchor (cap.down (Nat.le_of_lt l))),
      e.no (by decide) v,need (e.no (by decide) r)⟩

#print axioms busyPair
end Rise
end Account
end Bias
end WordRAM.Native
