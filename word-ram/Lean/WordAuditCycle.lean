import WordAuditRearm
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


def returnTo (stop:Nat) := restore ++ [.ordinary (.jump stop)]

def cycle (pc stop miss:Nat) :=
  padded pc (pc+64) (pc+67) ++ (returnTo stop ++ returnTo miss)

theorem Template.finish (h:Template σ cursor base p q d v) (frame:Agenda.Frame σ τ p q v)
    (L:Lines b pc (returnTo stop) prog) (start:τ.pc.val=pc) (dst:Small b stop) :
    ∃υ,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) 3 ∧
      υ.pc.val=stop ∧ Template υ cursor base p q d v ∧
      index υ 6=index τ 6 ∧ Agenda.Frame σ υ p q v := by
  unfold returnTo at L
  obtain ⟨head,tail⟩:=Notify.segments L
  obtain ⟨y,run,pc',valid,keep,final,_,_⟩:=h.rearm (C:=C) (I:=I) (H:=H) frame head start
  have e:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨go y stop,H⟩) 1:=
    tail.issue (i:=0) (op:=.jump stop) (show 0<1 by decide) pc' rfl rfl
  have sm:Small b 6:=h.shape.directory.hi.down (by have:=h.root;omega)
  refine ⟨go y stop,run.append (.one e),idx_eq dst,?_,keep 6 sm (by decide) (by decide),?_⟩
  · exact valid.adjust valid.shape.prepare.head rfl (fun _ _ _ _ _=>rfl)
  exact ⟨final.keep,final.data,final.out⟩

theorem Template.returned {answer:Option Nat}
    (h:Template σ cursor base p q d v) (frame:Agenda.Frame σ τ p q v)
    (L:Lines b pc (returnTo stop ++ returnTo miss) prog)
    (obs:Notify.Answer τ pc (pc+3) answer) (dst:Small b stop) (alt:Small b miss) :
    ∃υ,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) 3 ∧
      Notify.Answer υ stop miss answer ∧ Template υ cursor base p q d v ∧ Agenda.Frame σ υ p q v := by
  obtain ⟨ok,absent⟩:=Notify.segments L
  cases answer with
  | none=>
    obtain ⟨y,run,pc',valid,_,final⟩:=h.finish (C:=C) (I:=I) (H:=H) frame absent obs alt
    exact ⟨y,run,pc',valid,final⟩
  | some i=>
    obtain ⟨y,run,pc',valid,ans,final⟩:=h.finish (C:=C) (I:=I) (H:=H) frame ok obs.1 dst
    exact ⟨y,run,⟨pc',ans.trans obs.2⟩,valid,final⟩

def quote (G r w:Nat) := 186*G+1+(4*(2^depth (6*G))+1)+
  Notify.price G r w (depth (6*G)) (2^depth (6*G))+3

theorem Template.release {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (cycle pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z) (parent:index σ 14=g) (scale:index σ 15=grand u)
    (h:Template σ cursor base p q (depth (6*grand u)) (2^depth (6*grand u))) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (2^depth (6*grand u)) ∧
        Template τ cursor base p q (depth (6*grand u)) (2^depth (6*grand u)) ∧
        cost≤quote (grand u) r w) := by
  unfold cycle at L
  have limit:Small b (pc+70):=L.cap
  obtain ⟨body,tail⟩:=Notify.segments L
  have hi:Small b (index σ 8+(axes x).length):=by
    obtain ⟨_,live⟩:=track
    have bound:(axes x).length≤6*grand u:=(a.state.bounded live).2
    have lt:=Nat.le_trans bound room
    exact (inside σ 22).down (by rw [h.tail];omega)
  have sh:=h.shape
  rw [parent,scale] at sh
  obtain ⟨k,δ,someKey,perform⟩:=padded_issue (C:=C) (I:=I) (H:=H) (mapping:=mapping)
    (c:=c) (r:=r) (w:=w) track paid issue mj body atPc (limit.down (by omega)) (limit.down (by omega))
    axesDeck hi bank pin orig (by have:=h.openAt;omega) h.stay h.tail sh
  refine ⟨k,δ,someKey,?_⟩
  intro resident entry
  obtain ⟨s,Y,cost,run,hit,frame,pay⟩:=perform resident entry
  obtain ⟨υ,back,answer,valid,final⟩:=
    h.returned (C:=C) (I:=I) (H:=Y) frame tail hit finish absent
  exact ⟨υ,Y,_,run.append back,answer,final,valid,Nat.add_le_add_right pay 3⟩

#print axioms Template.release
end Foreign.Weave
end WordAudit
