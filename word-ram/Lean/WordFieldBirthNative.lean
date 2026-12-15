import WordFieldBirthRelay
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


theorem roll (v:Assembled sc u z old buf V M dec m base tag ctr)
    (e:Centers.Intact V M m V' M') (le:m≤n):
    Assembled sc u z old buf V' M' dec n base tag ctr:=
  ⟨v.fixed.keep e le,fun _ mi p=>e.label le (v.raw _ mi p),
    fun _ mi p _ mk eq=>(v.group _ mi p _ mk eq).keep e le⟩

def cycleAt (pc:Nat):List Code:=install pc ++ block (pc+25)
theorem length (pc:Nat):(cycleAt pc).length=125:=rfl

structure Residue (old:Sheet F P) (H D:File b):Prop where
  other:∀p,Small b p→p≠13→∀j,Small b j→∀k,Small b k→get D.main .gram p j k=get H.main .gram p j k
  high:∀j,Small b j→∀k,Small b k→j=0 ∨ 2<k→get D.main .gram 13 j k=get H.main .gram 13 j k
  raw:∀i∈axes old,get D.main .gram 13 (i+1) 0=get H.main .gram 13 (i+1) 0
  sender:∀i,role old i=.plus→get D.main .gram 13 (i+1) 1=get H.main .gram 13 (i+1) 1

theorem join (en:Enabled T sc u old) (space:Small b (capacityN u.n)) (c:Small b 66)
    (r:Relay old H U) (s:Shield old U D):Residue old H D:=by
  have w:Small b 13:=c.down (by decide)
  refine ⟨fun _ sx ne _ sj _ sk=>(s.kept _ sx _ sj _ sk (by omega)).trans
      (r.general _ sx _ sj _ sk (by omega)),?_,?_,?_⟩
  · intro j sj k sk cond
    exact (s.kept _ w _ sj _ sk (by omega)).trans (r.general _ w _ sj _ sk (by omega))
  · intro i mi
    exact (s.kept _ w _ (space.down ((Packed.high en.legal en.reached).2 _ mi)) 0 small_zero
      (by omega)).trans (r.old _ mi _ (by decide))
  exact fun _ p=>(s.plus _ p).trans
    (r.old _ (en.reached.authorized.1.state.mounted.st.armed.ready.live.live p) _ (by decide))

/-- The conditional newborn tip and the full active-sender transition execute
on one fixed image, both with the exact allocation increments. -/
theorem native (front tail:List Code) (pc:Small b (front.length+124))
    (en:Enabled T sc u old) (input:WordSize.Axis.Integers sc u W) (big:2*maxPrice u W≤K)
    (tr:Debit rd G a E bill) (step:rd.step=some a)
    (nreg:Probe.index σ 19=capacityN u.n)
    (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (src:Ledger H sc u old V M dec m [])
    (focus:Focused sc u a V M dec m d) (cover:WordRoll.Covers dec (grand u))
    (book:Archive H.main old (capacityN u.n)) (layout:Layout H z old base d tag ctr)
    (track:tracks H.main 0 (capacityN u.n) (number a.line.desk)) (model:Model H.main (capacityN u.n) a.line.desk)
    (top:Placed H.main a) (ix:Index H.main (capacityN u.n) a.book)
    (live:Live H.main (capacityN u.n) a.line.desk.s)
    (cfg:Const H.env) (dig:atReg H.env .dig 0) (hit:atReg H.env .hit m)
    (flag:atReg H.env .blk (Stamp.added old bill).toNat)
    (tab:TripleTable H V M m r w K)
    (pair:RoomFor b 2 1 K w 1 1)
    (room:Room b w K r limit price) (space:m+1+2*(Raw.birth old a).length≤limit):
    let l:=m+(Stamp.added old bill).toNat+2*(Raw.birth old a).length
    ∃D q V' M',Run C I (front++cycleAt front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+125))) q ∧
      q≤149+birthFee r w m+5600*capacityN u.n+(Raw.birth old a).length*price ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧ Ledger D sc u a V' M' dec l [] ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Residue old H D:=by
  have size:Small b (capacityN u.n):=by rw [←nreg];exact (σ.ix (idx b 19)).isLt
  obtain ⟨A,p,L,S,g,charge,t,c,keep,f,_,log⟩:=installTip (C:=C) (I:=I) (σ:=σ)
    src en input tr step focus cover (by omega) front (block (front.length+25)++tail)
    (pc.down (by omega)) cfg dig hit tab top ix track live size flag layout.focus pair
    (room.cap.down (by omega))
  have offered:=f.provide en a₀ st bank record src tr focus cover book layout track model
    (Nat.le_add_right m (Stamp.added old bill).toNat) keep cfg.space size
  have len:(front++install front.length).length=front.length+25:=by rw [List.length_append];rfl
  have one:(Stamp.added old bill).toNat≤1:=by cases Stamp.added old bill<;>decide
  obtain ⟨D,q,V',M',h,cost,z,u',done,v,s⟩:=loadFrom (C:=C) (I:=I) (front++install front.length)
    tail (pc.down (by rw [len])) (en.move step) input cover big en tr nreg room c t offered log (by omega)
  rw [len] at h
  simp only [cycleAt,List.append_assoc] at h g ⊢
  refine ⟨D,_,V',M',g.append h,by omega,z,u',done,?_,join en size cfg.space f s⟩
  intro i mi
  obtain ⟨l,r⟩:=v i (by omega)
  exact ⟨l.trans (keep _ mi).1,r.trans (keep _ mi).2⟩

#print axioms native
end Rise
end Account
end Bias
end WordRAM.Native
