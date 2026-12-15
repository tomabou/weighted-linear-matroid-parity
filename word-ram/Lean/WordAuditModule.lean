import WordAuditNotify
import WordCPUFork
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

namespace Foreign.Notify
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

def moduleAt (pc stop miss:Nat) :=
  route (pc+9) stop miss ++
  (Agenda.reader (pc+36) (pc+21) ++
  (Merge.code (pc+21) (pc+9) ++ (Bisect.link (pc+41) ++ Bisect.code (pc+41) stop)))

theorem module_size (pc stop miss:Nat) : (moduleAt pc stop miss).length=51:=rfl

theorem segments {A B:List Code} (L:Lines b pc (A++B) prog) :
    Lines b pc A prog ∧ Lines b (pc+A.length) B prog := by
  have large:=L.cap
  rw [List.length_append] at large
  refine ⟨⟨large.down (by omega),?_⟩,⟨large.down (by omega),?_⟩⟩
  · intro i hi
    rw [L.line _ (by rw [List.length_append];omega)]
    simp [List.getD,List.getElem?_append_left hi]
  intro i hi
  rw [Nat.add_assoc,L.line _ (by rw [List.length_append];omega)]
  simp [List.getD,List.getElem?_append_right (show A.length≤A.length+i by omega)]

theorem assembly (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) :
    Lines b pc (route (pc+9) stop miss) prog ∧
    Bisect.Host b (pc+9) (pc+21) (pc+36) (pc+41) stop prog := by
  unfold moduleAt at L
  obtain ⟨first,tail⟩:=segments L
  obtain ⟨read,tail⟩:=segments tail
  obtain ⟨merge,tail⟩:=segments tail
  obtain ⟨bridge,seek⟩:=segments tail
  have lim:Small b (pc+51):=L.cap
  exact ⟨first,⟨read,merge,lim.down (by omega)⟩,bridge,seek,finish⟩

/-- Resident data and shape-only tables at module entry. -/
structure AtDoor (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (σ:State b f)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w pc cursor p q base d:Nat) (V:Store) : Prop where
  init:σ.pc.val=pc
  large:Small b 16
  entryAt:index σ 16=name (entry x k)
  deck:Bisect.ReadyDeck (go σ (pc+9)) (pc+9) cursor p q base g (grand u) d name (chosen x j)
  eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux
  masks:Layout sc u x k j H.aux mapping r w c g
  active:Panel sc u x k j H.aux c g (name (entry x k))

def Answer (τ:State b f) (stop miss:Nat) (answer:Option Nat) :=
  match answer with
  | none=>τ.pc.val=miss
  | some i=>τ.pc.val=stop ∧ index τ 6=i

def price (G r w d n:Nat) := 33+28*G+Bisect.fee G r w d n

theorem process (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) (absent:Small b miss)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (src:Bids (grand u) sc x δ j tag) (size:(chosen x j).length≤2^d)
    (state:AtDoor sc u x k j σ H name tag mapping c g top m r w pc cursor p q base d V) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q (chosen x j).length ∧
      cost≤price (grand u) r w d (chosen x j).length := by
  obtain ⟨initial,rest⟩:=assembly L finish
  have parent:index σ 14=g:=state.deck.parent
  have count:index σ 15=grand u:=state.deck.count
  obtain ⟨cost,run,e,fee⟩:=route_run (C:=C) (I:=I) initial state.init state.large
    parent count state.entryAt state.eq pre sites state.active
  have act:=activate pre sites child
  unfold splitAt at run
  unfold price
  by_cases hit:grand u+j∈(qtile u x k).units
  · rw [ite_eq_left hit]
    rw [ite_eq_left (act.mpr hit)] at run
    by_cases gate:x.book.sets j (entry x k)=true
    · rw [ite_eq_left gate] at run
      have winner:entry x k=(qtile u x k).port (grand u+j):=by
        apply (sites.choose (δ:=δ) child hit).mp
        unfold Doorway.opens
        exact (ite_eq_left gate).mpr rfl
      have output:index (set σ 6 (index σ 16)) 6=name ((qtile u x k).port (grand u+j)):=by
        rw [set_ok (inside σ 16),state.entryAt,winner]
      have clean:=Bisect.Frame.move σ (state.large.down (by decide : 6≤16)) (.inl rfl) (index σ 16)
      refine ⟨_,_,_,run,⟨idx_eq finish,output⟩,⟨?_,clean.data,clean.out⟩,by omega⟩
      intro i si scratch _ _
      exact clean.keep _ si (by omega) (by omega)
    rw [ite_eq_right gate] at run
    obtain ⟨τ,Y,t,go',pc',out,_,frame,cap⟩:=
      Bisect.release (C:=C) (I:=I) rest pre axis sites child hit (Bool.eq_false_iff.mpr gate) src
        size state.deck e state.masks
    exact ⟨τ,Y,_,run.append go',⟨pc',out⟩,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rw [ite_eq_right hit]
  rw [ite_eq_right (fun h=>hit (act.mp h))] at run
  exact ⟨_,_,_,run,idx_eq absent,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,by omega⟩


/-- The actual Rotor event supplies the child, release witness and source
digits. The RAM premise describes physical storage, not an oracle call. -/
theorem on_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (moduleAt pc stop miss) prog)
    (finish:Small b stop) (absent:Small b miss) :
    ∃ k δ,t.key=some (k,δ) ∧ (∃tag,Bids (grand u) sc x δ j tag) ∧
      ∀tag,Bids (grand u) sc x δ j tag→
      AtDoor sc u x k j σ H name tag mapping c g top m r w pc cursor p q base
        (depth (6*grand u)) V→
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (chosen x j).length ∧
        cost≤price (grand u) r w (depth (6*grand u)) (chosen x j).length := by
  obtain ⟨_,active⟩:=track
  have size:(chosen x j).length≤6*grand u:=
    Nat.le_trans (List.length_filter_le _ _) (a.state.bounded active).2
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    let pre:=a.before closed
    refine ⟨_,δ,rfl,relative pre child.key δ,?_⟩
    intro tag src state
    exact process L finish absent pre trail.structural.2.2.2.1 sites child src
      (Nat.le_trans size room) state
  | _ => contradiction

#print axioms on_issue

#print axioms assembly
#print axioms process
end Foreign.Notify
end WordAudit
