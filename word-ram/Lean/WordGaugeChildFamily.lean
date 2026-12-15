import WordAuditBindMaster
import WordGaugeChildLoop
namespace WordAudit.Anchor.Primer
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}



open WordAudit.Foreign.Exact.Pane
open Ingest (bit)

theorem signals (r:Realized sc u x k t) (d:Nat) (ld:d<grand u) (pos:i=2*d ∨ i=2*d+1):
    Stripe.active (delta u x k d)=bit (decide (i∈bitReal sc u x.pre.line x.book k)):=by
  have e:=pair_support r.pre r.sites d ld pos
  by_cases h:delta u x k d=0
  · have off:i∉bitReal sc u x.pre.line x.book k:=fun yes=>e.mp yes h
    simp [Stripe.active,h,off,bit]
  simp [Stripe.active,h,e.mpr h,bit]

theorem oriented (s:Master sc u z x buf k t H name top r w N base m V) (d:Nat) (ld:d<grand u):
    Spray.Sign.sign H.main d=2*ForestLine.coeff x.pre.line.desk.shelf.B d:=by
  have st:=s.real.pre.state.mounted.st
  have plain:2*d∈ParityBud.ends (graph u):=_root_.of_decide_eq_true
    ((PortEpoch.Physical.Sparse.raw_iff s.real.pre.state.even _).mpr (by omega))
  have live:2*d∈axes x.pre:=st.rowOrder.mem_iff.mpr (List.mem_append_left _ plain)
  rw [Spray.Sign.sign,(s.aim.decode _ live).row,Chrono.Decode.side,ForestLine.coeff,ParityGrowth.sign]
  by_cases yes:2*d∈x.pre.line.desk.shelf.B
  · rw [ite_eq_left ((st.bareBit plain).mpr yes),ite_eq_left yes];decide
  rw [ite_eq_right (mt (st.bareBit plain).mp yes),ite_eq_right yes];decide

theorem family (s:Master sc u z x buf k t H name top r w N base m V)
    (im:Images H Y V (grand u) m r w k (delta u x k)):
    Children.Family sc u z x buf k t Y name (desc w (grand u)) top r w N base m V:=by
  have mem (j:Nat) (mj:j∈t.children):j∈x.book.cs ∧ asks x.book k j=true:=by
    rw [s.real.children] at mj
    exact ⟨List.mem_reverse.mp (List.mem_filter.mp mj).1,(List.mem_filter.mp mj).2⟩
  refine ⟨?_,fun _ mi=>s.tabs.sm mi,fun _ mj=>s.cut _ (mem _ mj).1,
    by rw [im.main,s.sr],by rw [im.main,s.sw]⟩
  intro j mj
  obtain ⟨rank,test⟩:=mem _ mj
  have st:=s.auth.state.mounted.st
  have dk:=Slice.docket st s.auth.state.mounted.stock.cab
  have child:Child x.book j k:=(asked dk s.real.sites.mem rank).mp test
  obtain ⟨M,ledger⟩:=s.center
  have val:=childRows s.orig s.low s.stable s.real.pre s.real.sites s.valid child ledger s.cover
  have bound:=s.cap
  have small:=s.range
  refine ⟨by rw [im.main];exact s.input,by rw [im.main];exact s.tabs.all,
    by rw [im.main];exact s.routes,s.age,bound.down (by omega),s.capacity,rank,
    (s.tabs.sides _ rank).1,st.escrow.loc.scope _ rank _ (dk.both rank).1,
    (Stripe.identities s.real s.same).1,s.size,s.tabs.sm s.real.sites.mem,s.safe,
    s.rev,s.norm,im.table,val,?_,?_,?_,im.chart⟩
  · exact fun d ld=>(im.orient d ld).trans (oriented s d ld)
  · exact fun d ld=>(im.flag d ld).1.trans (signals s.real d ld (.inl rfl))
  intro i hi
  have z:i=2*(i/2) ∨ i=2*(i/2)+1:=by omega
  have li:i/2<grand u:=by omega
  have e:=signals s.real _ li z
  refine Eq.trans ?_ e
  rcases z with odd|even
  · exact (congrArg (fun p=>WordRAM.get Y.aux .coeff p 4 k) odd).trans (im.flag _ li).2.1
  exact (congrArg (fun p=>WordRAM.get Y.aux .coeff p 4 k) even).trans (im.flag _ li).2.2

#print axioms family
end WordAudit.Anchor.Primer

