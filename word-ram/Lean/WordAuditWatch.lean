import WordAuditCycle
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


namespace Watch
def saved (reg:Reg) : Bool :=
  match reg with
  | .outer | .inner | .blk | .seen | .labels | .blocks => false
  | _ => true

def valid : Code → Bool
  | .ordinary .. | .branch .. => true
  | .capture d _ | .lit d _ | .compute _ d _ | .loadWeight d _ => !saved d
  | .execute true (.store .label .zero .zero .zero _) => true
  | _ => false

def clean (op:Code) : Code := if valid op then op else .ordinary .abort

theorem exact_cycle : (cycle pc stop miss).map clean = cycle pc stop miss := by rfl

def kept (H Y : File b) : Prop := Y.main = H.main ∧
   (∀a i j k,Y.aux a i j k ≠ H.aux a i j k → a=.label ∧ i.val=0 ∧ j.val=0 ∧ k.val=0) ∧
   (∀d,saved d → Y.env d=H.env d)

theorem kept.refl (H:File b) : kept H H := ⟨rfl,fun _ _ _ _ e=>False.elim (e rfl),fun _ _=>rfl⟩
theorem kept.trans {A B D:File b} (ab:kept A B) (bd:kept B D) : kept A D := by
  refine ⟨bd.1.trans ab.1,?_,fun d ok=>(bd.2.2 _ ok).trans (ab.2.2 _ ok)⟩
  intro a i j k ne
  by_cases e:D.aux a i j k=B.aux a i j k
  · exact ab.2.1 a i j k (fun h=>ne (e.trans h))
  exact bd.2.1 a i j k e

theorem kept.bank (h:kept H Y) : Keep H.aux Y.aux := by
  intro a i j k ok
  unfold WordRAM.get
  by_cases e:Y.aux a (idx b i) (idx b j) (idx b k)=H.aux a (idx b i) (idx b j) (idx b k)
  · rw [e]
  obtain ⟨rfl,_,zero,_⟩:=h.2.1 _ _ _ _ e
  rcases ok with h|h|⟨_,small,nz⟩
  · contradiction
  · contradiction
  exact False.elim (nz ((idx_eq small).symm.trans zero))

theorem reg_write {d:Reg} {e:Int} (v:(!saved d)=true) :
    kept H {H with env:=bind H.env d e} := by
  refine ⟨rfl,fun _ _ _ _ ne=>False.elim (ne rfl),?_⟩
  intro i s
  have ne:i≠d:=by rintro rfl; simp [s] at v
  simp [WordRAM.bind,ne]

theorem zero_val {j n:Nat} (e:Eval mem ρ .zero j n) : j=0 := by
  generalize hx : (j:Int) = z at e
  cases e
  omega

theorem store_write {e:Expr} {n:Nat} (run:Exec H.aux H.env
    (.store .label .zero .zero .zero e) mem n) :
    kept H {H with aux:=mem} := by
  cases run with
  | store x y z _ =>
    obtain rfl:=zero_val x
    obtain rfl:=zero_val y
    obtain rfl:=zero_val z
    refine ⟨rfl,?_,fun _ _=>rfl⟩
    intro a i j k ne
    by_cases eq:a=.label ∧ i.val=0 ∧ j.val=0 ∧ k.val=0
    · exact eq
    exact False.elim (ne (ite_eq_right eq))

variable {s t:Machine b f} {cost:Nat}
theorem store_ok {lane:Bool} {c:Cmd} (ok:valid (.execute lane c)=true)
    (run:Exec (H.bank lane) H.env c mem cost) : kept H (H.save lane mem) := by
  unfold valid at ok
  split at ok
  all_goals try contradiction
  rename_i e
  cases e
  exact store_write (H:=H) run

theorem step {o:Out b f} {op:Code}
    (ok:valid op=true) (d:Do C I σ H op o cost) (e:o=.step t) : kept H t.file := by
  cases d with
  | core op =>
    unfold lift at e
    split at e <;> cases e
    exact kept.refl H
  | capture => cases e;exact reg_write ok
  | lit => cases e;exact reg_write ok
  | weight => cases e;exact reg_write ok
  | compute => cases e;exact reg_write ok
  | execute run => cases e;exact store_ok ok run
  | prepare => contradiction
  | branch => cases e;exact kept.refl _

theorem getD (prog:List Code) (n:Nat) :
    (prog.map clean).getD n (.ordinary .abort) =
    clean (prog.getD n (.ordinary .abort)) := by
  simp only [List.getD,List.getElem?_map]
  cases prog[n]? <;> rfl

theorem slice {chunk:List Code} (L:Lines b pc chunk prog) (h:chunk.map clean=chunk) :
    Lines b pc chunk (prog.map clean) := by
  refine ⟨L.cap,?_⟩
  intro i hi
  rw [getD,L.line _ hi,←getD,h]

theorem tick (d:WordRAM.Native.Tick C I (prog.map clean) s (.step t) cost) :
    WordRAM.Native.Tick C I prog s (.step t) cost ∧ kept s.file t.file := by
  unfold WordRAM.Native.Tick WordRAM.Native.fetch at *
  rw [getD] at d
  unfold clean at d
  split at d
  · exact ⟨d,step (by assumption) d rfl⟩
  cases d

theorem run {o:Out b f} (d:Run C I (prog.map clean) s o cost) (e:o=.step t) :
    Run C I prog s o cost ∧ kept s.file t.file := by
  induction d with
  | one op =>
    cases e
    exact ⟨.one (tick op).1,(tick op).2⟩
  | more op tail ih =>
    obtain ⟨next,later⟩:=ih e
    exact ⟨.more (tick op).1 next,(tick op).2.trans later⟩

#print axioms run
end Watch

theorem Template.certified {bill:Bill} {t:WordAudit.Tick F P}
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
        Watch.kept H Y ∧ cost≤quote (grand u) r w) := by
  obtain ⟨k,δ,found,go⟩:=Template.release (C:=C) (I:=I) (H:=H) (mapping:=mapping)
    (c:=c) (r:=r) (w:=w) track paid issue mj (Watch.slice L Watch.exact_cycle) atPc
    finish absent axesDeck bank pin orig parent scale h
  refine ⟨k,δ,found,?_⟩
  intro resident entry
  obtain ⟨τ,Y,cost,run,ans,safe,tmpl,pay⟩:=go resident entry
  obtain ⟨path,file⟩:=Watch.run run rfl
  exact ⟨τ,Y,cost,path,ans,safe,tmpl,file,pay⟩

#print axioms Template.certified
end Foreign.Weave
end WordAudit
