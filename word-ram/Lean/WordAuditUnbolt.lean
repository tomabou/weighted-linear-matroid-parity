import WordAuditRetain
import WordAuditLocker
/-! The caller supplies a live-axis directory, not the chosen set or the answer. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
open WordAudit.Foreign.Select (Resident)
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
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


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
variable {R B A:Nat}

open WordRAM.FieldCPU.Arena (Low pinned)
open StencilPort (header)

def hub (start pc:Nat) := emit (unbank 7) start ++ dock (start+width (unbank 7)) pc
theorem vaultDriver {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog) (location:Lines b start (hub start pc) prog) (atPc:σ.pc.val=start)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab N ptr X σ n)
    (buffer:Buffer recipe.tab S N W ptr X)
    (holes:Holes recipe.tab N ptr X p q (2^depth (6*grand u)))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (park:Vault σ cursor base p q (depth (6*grand u)) (2^depth (6*grand u)))
    (dir:Pane.Directory b B ptr N X x.line name) (live:OnHeader σ X ptr N)
    (below:∀i∈axes x,name i<N) (length:(axes x).length≤N)
    (toLeft:ptr+16*N≤index σ 25)
    (clean:index σ 25+(axes x).length≤cursor)
    (atVault:index σ 10=cursor+7)
    (srcAt:index σ 26=ptr+15*N) (count:index σ 24=(axes x).length)
    (sm:Small b (n+15+deckCost (axes x).length))
    (parent:index σ 14=g) (scale:index σ 15=grand u)
    (resident:∀k δ,t.key=some (k,δ)→Resident sc u z x buf k j H name mapping c g top r w ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      Vault υ cursor base p q (depth (6*grand u)) (2^depth (6*grand u))→
      OnHeader υ X ptr N→
      Shown C ctrl recipe.tab N ptr X υ (n+15+deckCost (axes x).length+due (grand u) r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (15+(deckCost (axes x).length+(due (grand u) r w+host))) := by


  unfold hub at location
  obtain ⟨head,body⟩:=Notify.segments location
  rw [span] at body
  have cap:Capped (index σ) n:=by
    intro i
    have e:=shown.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  obtain ⟨τ,fee,run,price,pos,stow,off,data,res⟩:=
    park.unlock (C:=C) (I:=env C u weights) (H:=H) atVault head atPc cap (sm.down (by omega))
  have pre':Start prog u (pack ctrl X (pc+2)) (n+15):=
    ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
      (by omega)⟩,Nat.le_trans pre.prog (by omega),
      Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  have ptrLo:=dir.lo
  have aLeft:=park.2.1
  have pLeft:=park.2.2.1
  have qLeft:=park.2.2.2.1
  have next:Shown C ctrl recipe.tab N ptr X τ (n+15):=by
    refine ⟨?_,data.trans shown.data,res.trans shown.out,?_⟩
    · intro i si pin
      refine Eq.trans ?_ (shown.keep i si pin)
      have min:=StencilQuiet.low recipe.tab
      have high:=holes.end₁
      have floor:26<p:=by omega
      have last:26<X.ix (header recipe.tab+1):=Nat.lt_of_lt_of_le floor
        (Nat.le_trans (Nat.le_add_right _ _) high)
      rcases pin with hl|he|⟨hm,_⟩|hh
      · exact off i si (.inl hl)
      · exact off i si (.inr (.inl he))
      · exact off i si (.inr (.inr (.inr (by omega))))
      exact off i si (.inr (.inr (.inr (by omega))))
    intro i _
    have before:Low σ n:=by
      intro i
      have e:=shown.low _ i.isLt
      rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at e
      exact e
    exact Nat.le_trans (WordRAM.FieldCPU.Arena.bound before pre.prog run (idx b i))
      (Nat.add_le_add_left price n)
  have lane (i:Nat) (lo:14≤i) (hi:i<21 ∨ 24≤i ∧ i≤26):index τ i=index σ i:=
    off i (L.low.down (by omega)) (by omega)
  have on:OnHeader τ X ptr N:=by
    intro i lo hi
    exact (off i (dir.cap.down (by have:=dir.hi;omega)) (by omega)).trans (live i lo hi)
  have eq:=lane 25 (by decide) (by decide)
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right price _)
    (.host run (stableDriver track paid issue mj L body pos finish absent pre' next buffer holes
      bank pin orig stow dir on below length (by omega)
      ⟨by omega,by omega,by omega,by omega⟩
      ((lane 26 (by decide) (by decide)).trans srcAt)
      ((lane 24 (by decide) (by decide)).trans count) sm
      ((lane 14 (by decide) (by decide)).trans parent)
      ((lane 15 (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) (r:=r) (w:=w) ?_ ?_))
  · intro k δ key
    obtain ⟨ok,entry⟩:=resident k δ key
    exact ⟨ok,(lane 16 (by decide) (by decide)).trans entry⟩
  intro k δ key v Y pcDone answer stable done
  refine tail k δ key v Y pcDone answer ?_ ?_ done
  · have ok:Small b (cursor+8):=by
      obtain ⟨ρ,t,_⟩:=park.2.2.2.2
      exact t.shape.prepare.hi.down (by omega)
    refine park.keep ok ?_
    intro i si lo l r
    exact (stable i si (by omega) l r (.inr (by omega))).trans (off i si (by omega))
  intro i lo hi
  have si:Small b i:=dir.cap.down (by have:=dir.hi;omega)
  exact (stable i si (by omega) (by omega) (by omega) (.inl (by omega))).trans (on i lo hi)

#print axioms vaultDriver
end Foreign.Weave
end WordAudit
