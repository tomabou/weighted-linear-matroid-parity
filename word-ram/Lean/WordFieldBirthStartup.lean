import WordFieldBirthStart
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

open Pay (Pool Current)
open Low32.Chrono.Tint.Photo (Taken)
open Centers (Archived Intact)

open Pay.Cycle (Fixed labelAtRow)

open Low32.Salary.Gather (desc)
open Pay.Cycle (groupBill groupCount pairCode Untouched)
open Reentry (Restarted)
open Centers (output Catalog phaseFee)
variable {c:Cursor sc u} {cold:Nat}

def beginCode (pc:Nat):=Seeds.archived pc++Pay.Cycle.pairCode true 19 (pc+106)
theorem beginCode_length (pc:Nat):(beginCode pc).length=139:=by
  rw [beginCode,List.length_append,Seeds.archived_length,Pay.Cycle.pairLen]

def startupCost (c:Cursor sc u) (r w price:Nat):=
  phaseFee c r w+(58+42*(capacityN u.n+1)+92*(after c).book.cs.length)+
  (14+170*capacityN u.n+(Raw.plus (after c)).length*price)+
  groupBill true (after c) (after c) (after c) (capacityN u.n) r w (2000*grand u+10)

theorem startup (front tail:List Code) (pc:Small b (front.length+138))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Seeds.Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M) (chart:Reentry.Chart (after c) H.main (capacityN u.n+1))
    (cur:Current H.main (capacityN u.n) (after c))
    (model:Model H.main (capacityN u.n) (after c).line.desk)
    (bank:Raw.LowBank sc (grand u) (after c).book buf):
    let z:=after c
    let dec:=desc w (grand u)
    let m:=beginAt c
    ∃D q V' M',Run C I (front++beginCode front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+139))) q ∧ q≤startupCost c r w price ∧
      ReadyFile D m ∧ TripleTable D V' M' m r w K ∧
      Ledger D sc u z V' M' dec m [] ∧
      Intact V M (Reentry.size c) V' M' ∧ Frame H D ∧
      Archived D.main z (baseOf c) (capacityN u.n+1) ∧
      Fixed sc u z z buf V' M' dec m (baseOf c) D.main ∧
      Focused sc u z V' M' dec m (Reentry.origin c) ∧
      get D.main .gram 13 0 1=Reentry.origin c ∧
      Current D.main (capacityN u.n) z:=by
  have en:=e.reenter busy
  have ok:=en.reached.authorized.1
  have cov:WordRoll.Covers (desc w (grand u)) (grand u):=by
    intro z i eq
    unfold desc at eq
    split at eq
    · simp only [Option.some.injEq] at eq;omega
    contradiction
  have sm:Small b 66:=s.env.constants.space
  have cap:Small b (capacityN u.n+1):=room.cap.down (by have:=(WordAudit.sizes en.legal).2.2;omega)
  have sz:Small b (capacityN u.n):=cap.down (by omega)
  obtain ⟨A,q,X,Y,L,S,r₀,c₀,cfg,t,log,p,g,cat,arc,blk⟩:=Seeds.archivedAt (C:=C) (I:=I) front
    (Pay.Cycle.pairCode true 19 (front.length+106)++tail) (pc.down (by omega)) e busy input big nreg room s chart cur.active model
  have h:=Frame.build sm blk
  have pend:=beginData (buf:=buf) en sz s h p g cat
  have positive:0<baseOf c:=by have:=s.focus.live;unfold baseOf;omega
  have cost:beginAt c≤2000*grand u+10:=by have:=startCount c;omega
  let f:=front++Seeds.archived front.length
  have len:f.length=front.length+106:=by unfold f;rw [List.length_append,Seeds.archived_length]
  obtain ⟨D,q',V',M',r₁,c₁,tab,pub,fixed,ar,keep,msg⟩:=Pay.Cycle.groupRun (C:=C) (I:=I)
    true en en input big bank cov (h.current sm cur) (fun e=>nomatch e) arc positive pend
    room.full room.cap t nreg cap sm cfg.hit (Packed.high en.legal en.reached).2 cost
    f tail (pc.down (by rw [len]))
  rw [len] at r₁
  have l:Reentry.size c≤output c:=by unfold output;omega
  have k:output c≤pre c:=Nat.le_add_right _ _
  have y:pre c≤beginAt c:=Nat.le_add_right _ _
  have data:=p.trans l (g.trans k keep)
  have done:Ledger D sc u (after c) V' M' (desc w (grand u)) (beginAt c) []:=by
    apply afterFresh (jobs:=fun _=>false) (pairs:=Pay.Cycle.pairs true (after c) (after c) (after c))
      ok sm log keep y fixed
    exact ⟨_,⟨fun _ _ _ _ _ _ _=>rfl⟩,msg⟩
  have fr:=h.more (U:=D) sm msg
  simp only [beginCode,f,List.append_assoc] at r₀ r₁ ⊢
  exact ⟨D,_,V',M',r₀.append r₁,Nat.add_le_add c₀ c₁,
    ⟨pub.dst,pub.blk,pub.dig,pub.fixed⟩,tab,done,data,fr,ar,fixed,
    Pay.Cycle.liftFocus data (by omega) s.focus,fr.org.trans s.pin,fr.current sm cur⟩

#print axioms startup
end Rise
end Account
end Bias
end WordRAM.Native
