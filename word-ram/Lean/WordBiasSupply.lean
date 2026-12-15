import WordBiasLookup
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

open Low32 (Const)
open Low32.Ingest (dir bit)
open Low32.Chrono (Index tracks)
open Low32.Chrono.Tint (number)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {g:Stamp.Birth F P}

def tune:List Code:=
  [.compute false .ti freshKey,.compute false .old freshEnd,.compute false .outer freshParent,
   .lit .dig 0,.lit .blk 0]

theorem prepareTip {xs:List Nat} (front tail:List Code) (pc:Small b (front.length+4))
    (cfg:Const H.env) (hit:atReg H.env .hit m) (tab:TripleTable H V M m r w K)
    (ok':Ready sc u post') (a₀:Attached a.line post'.line post'.book k)
    (top:Placed H.main post') (head:post'.book.cs=k::xs)
    (ix:Index H.main N post'.book) (map:tracks H.main 0 N (number post'.line.desk))
    (live:Live H.main N post'.line.desk.s)
    (bound:∀i∈axes post',i<N) (room:Small b (parent post'.line (tip post'.book k)+1)) :
    ∃U,Run C I (front++tune++tail) (atPC σ H front.length)
      (.step (atPC σ U (front.length+5))) 129 ∧
      TripleTable U V M m r w K ∧ Published U (tip post'.book k) m ∧
      atReg U.env .outer (parent post'.line (tip post'.book k)+1:Nat) ∧
      U.main=H.main ∧ U.aux=H.aux := by
  have mk : k∈post'.book.cs:=by rw [head];simp
  have ok (j:Nat) (hj:j<5) := pc.down (show front.length+j≤front.length+4 by omega)
  have ent (j:Nat) (hj:j<5):=WordBootCell.embedded front tune tail j hj
  let A:=save H .ti k
  let B:=save A .old (dir (tip post'.book k))
  let J:=save B .outer (dir (parent post'.line (tip post'.book k)))
  let Z:=save J .dig 0
  let U:=save Z .blk 0
  obtain ⟨p,sm⟩:=fetchKey cfg top head
  have t0:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.ti)
    (ok 0 (by decide)) (ent 0 (by decide)) p (nat_fits sm)
  have key : atReg A.env .ti k:=ownEnv H .ti (nat_fits sm)
  have cn:Const A.env:=⟨cfg.one,cfg.neg,cfg.space⟩
  obtain ⟨q,l⟩:=fetchEnd cn key ix mk (bound _ (ok'.state.mounted.st.escrow.axes mk).1)
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.old)
    (ok 1 (by decide)) (ent 1 (by decide)) q (nat_fits l)
  have ptr:atReg B.env .old (dir (tip post'.book k)):=ownEnv A .old (nat_fits l)
  have cn':Const B.env:=⟨cfg.one,cfg.neg,cfg.space⟩
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.outer)
    (ok 2 (by decide)) (ent 2 (by decide))
    (fetchParent cn' ptr mk ok' a₀ map live (bound _ (tipIdle ok' mk).1) room) (nat_fits room)
  have zero:Fits b 0:=cfg.space.down (by decide)
  have t3:=litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.dig)
    (ok 3 (by decide)) (ent 3 (by decide)) zero
  have t4:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.blk)
    (ok 4 (by decide)) (ent 4 (by decide)) zero
  exact ⟨U,.more t0 (.more t1 (.more t2 (.more t3 (.one t4)))),
    ⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,
    ⟨⟨ptr,hit,ownEnv Z .blk zero,ownEnv J .dig zero⟩,⟨cfg.one,cfg.neg,cfg.space⟩⟩,
    ownEnv B .outer (nat_fits room),rfl,rfl⟩


def provision:=tune++newTip

theorem supply {xs:List Nat} (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post')
    (head:post'.book.cs=k::xs)
    (new:k∉Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill))
    (row:Label sc (Ground u) V M dec m i (Raw.offset a (parent post'.line (tip post'.book k))))
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+23))
    (cfg:Const H.env) (hit:atReg H.env .hit m) (tab:TripleTable H V M m r w K)
    (top:Placed H.main post') (ix:Index H.main N post'.book)
    (map:tracks H.main 0 N (number post'.line.desk))
    (live:Live H.main N post'.line.desk.s)
    (bound:∀i∈axes post',i<N) (prior:∀i∈axes a,i<N) (fit:Small b N)
    (loc:get H.main .gram 13 (parent post'.line (tip post'.book k)+1) 1=i)
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) :
    ∃D q V' M',Run C I (front++provision++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+24))) q ∧ q≤129+birthFee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D (tip post'.book k) (m+1) ∧
      TipFrame H D (tip post'.book k) m ∧ 0<m ∧
      Label sc (Ground u) V' M' dec (m+1) m (post'.book.p (tip post'.book k)) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  have mk:k∈post'.book.cs:=by rw [head];simp
  have wing:=attached tr mk new
  have parentIn:=ok.state.mounted.st.armed.ready.live.live (tipSource tr mk wing.fresh).1
  have space:=fit.down (show parent post'.line (tip post'.book k)+1≤N from prior _ parentIn)
  obtain ⟨U,p,t,s,o',same,_⟩:=prepareTip (C:=C) (I:=I) (σ:=σ)
    front (newTip++tail) (pc.down (by omega)) cfg hit tab tr.after wing top head ix map live bound space
  have len:(front++tune).length=front.length+5:=by rw [List.length_append];rfl
  obtain ⟨D,q,V',M',q₁,f,t₁,s₁,e,pos,z,keep⟩:=tipAtom (C:=C) (I:=I) (σ:=σ)
    h input tr step mk wing.fresh row o cover big (front++tune) tail (pc.down (by rw [len]))
    t s o' (by rw [same];exact loc) (by rw [same];exact org) room sm
  rw [len,List.append_assoc] at q₁
  rw [provision,←List.append_assoc front,List.append_assoc (front++tune)]
  exact ⟨D,129+q,V',M',p.append q₁,Nat.add_le_add_left f 129,t₁,s₁,
    ⟨e.row,fun b s d a c v x=>by rw [e.other _ s _ a _ v x,same]⟩,pos,z,keep⟩

#print axioms supply
end Bias
end WordRAM.Native
