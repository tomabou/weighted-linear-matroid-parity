import WordGrowWard
import WordGaugeMerge
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Merge
def page (g:Birth F P):=g.desk.clip g.fork g.tip g.bud
def stamp (g:Birth F P):=g.desk.s.tipKey g.fork+1

theorem pageAt (s:g.desk.s.before g.fork=some g.root) (i:Nat):
    number (page g) i = if i=g.bud then stamp g else
      if g.mask i=true then stamp g else number g.desk i:=by
  have axes:i∈(page g).shelf.axes ↔ i∈g.desk.shelf.axes ∨ (i=g.tip ∨ i=g.bud):=by
    rw [page,Desk.clip,Shelf.axisRead]
    change (_ ∨ g.desk.s.before g.fork≠none ∧ (i=g.tip ∨ i=g.bud)) ↔ _
    simp [s]
  unfold number
  simp only [axes]
  by_cases bt:i=g.bud
  · simp [bt,page,Desk.clip,Book.fold,stamp]
  by_cases tt:i=g.tip
  · simp [Birth.mask,area,tt,show g.tip≠g.bud by omega,page,Desk.clip,Book.fold,stamp]
  by_cases a:i∈g.desk.shelf.axes
  · by_cases k:g.desk.s.g.block i∈g.fork.keys g.desk.s.g.block
    · simp [bt,tt,a,k,page,Desk.clip,Book.fold,Cutout.fuse,stamp,Book.tipKey,Birth.mask,area]
    simp [bt,tt,a,k,page,Desk.clip,Book.fold,Cutout.fuse,Birth.mask,area]
  simp [bt,tt,a,Birth.mask,area]

def paintValue := iteE (isR .ti) (.reg .outer)
  (iteE (.load .gram (lit 7) (.reg .old) (inc .inner)) (.reg .outer) (readAt 0))
def paintOne := Double.putAt 0 (.reg .inner) paintValue
def paintAll := Cmd.loop .inner (.reg .terms) paintOne
def rate := 17+1+1+load paintValue+1+3

theorem paint (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (slot:atReg ρ .old k) (si:atReg ρ .inner i)
    (mask:get h .gram 7 k (dir i)=bit (g.mask i)) (row:get h .gram 8 0 i=number g.desk i)
    (mi:i<N):
    Reads h ρ paintValue (number (page g) i):=by
  rw [pageAt s]
  apply (check a si a.bud).ite
  · intro e;rw [ite_eq_left (_root_.of_decide_eq_true e)];exact .reg key
  intro e;rw [ite_eq_right (_root_.of_decide_eq_false e)]
  have read:Reads h ρ (.load .gram (lit 7) (.reg .old) (inc .inner)) (bit (g.mask i)):=by
    rw [←mask]
    exact .raw (.load (a.literal _ (by decide)) (var_read slot) (Ingest.Const.incAt a.toConst _ si
      (a.len.small.down mi))) (by decide)
  apply read.ite
  · intro t;rw [ite_eq_left t];exact .reg key
  intro t;rw [t,ite_eq_right (by decide),←row];exact read8 a.toConst si (by decide)

def paintRows (h:Mem b) (g:Birth F P) (n i:Nat):=∀j<n,
    get h .gram 8 0 j=if j<i then (number (page g) j:Int) else number g.desk j

theorem paintLoop (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (slot:atReg ρ .old k)
    (mask:∀i<N,get h .gram 7 k (dir i)=bit (g.mask i)) (rows:tracks h 0 N (number g.desk)):
    ∃o,Fees h ρ paintAll o (4+N*rate) ∧ Frame h o 8 0 ∧ tracks o 0 N (number (page g)):=by
  have aux (j:Nat) (hj:j≤N):
      ∃o d,Steps h ρ .inner paintOne j o d ∧ d≤1+j*rate ∧ Frame h o 8 0 ∧ paintRows o g N j:=by
    induction j with
    | zero => exact ⟨_,_,.start,by omega,.id,fun i m=>by rw [ite_eq_right (by omega)];exact rows i m⟩
    | succ j ih =>
      obtain ⟨z,d,e,l,f,v⟩:=ih (by omega)
      have sj:=a.len.small.down (show j≤N by omega)
      have active:get z .gram 7 k (dir j)=bit (g.mask j):=by
        rw [f.gr _ (a.space.down (by decide)) _ slot.small (.inl (by decide))]
        exact mask j hj
      have val:=v j hj
      rw [ite_eq_right (by omega)] at val
      have c:=a.step j
      have si:atReg (bind ρ .inner j) .inner j:=one_bound sj
      obtain ⟨t,p,fee⟩:=paint c s key slot si active val hj
      have fit:Fits b (number (page g) j):=by
        rw [pageAt s];split
        · exact key.fit
        split
        · exact key.fit
        rw [←val];exact Subtype.property _
      refine ⟨_,_,.step e sj (.store (c.literal _ (by decide)) (c.literal _ (by decide))
         (var_read si) p),?_,f.put _ _,?_⟩
      · rw [Nat.add_mul j 1 rate,Nat.one_mul];unfold rate at *;omega
      intro i mi
      rw [read_put _ _ _ (c.space.down (by decide)) small_zero (a.len.small.down (show i≤N by omega))
        _ _ _ fit,v i mi]
      by_cases z:i=j
      · subst i;simp
      rw [ite_eq_right (by simp [z])]
      split <;> split <;> first|rfl|omega
  obtain ⟨o,d,e,l,f,v⟩:=aux N (Nat.le_refl _)
  refine ⟨o,⟨_,.loop (var_read a.len) e,by omega⟩,f,?_⟩
  intro i mi
  rw [v i mi,ite_eq_left mi]

#print axioms paintLoop

theorem pageRoom (key:Small b (stamp g)) (live:Relay.Live h N g.desk.s) :
    ∀i,(page g).s.g.role i=.plus→Small b ((page g).s.g.block i+1):=by
  intro i l
  by_cases eq:(page g).s.g.block i=g.desk.s.tipKey g.fork
  · rw [eq];exact key
  have nt:¬(i=g.tip ∨ i=g.bud):=fun h=>eq (ite_eq_left h)
  have off:¬g.desk.s.activeKey g.fork (g.desk.s.g.block i):=by
    intro v
    apply eq
    unfold Book.activeKey at v
    change (if i=g.tip ∨ i=g.bud then g.desk.s.tipKey g.fork else g.fork.fuse g.desk.s.g.block i)=_
    rw [ite_eq_right nt,Cutout.fuse,ite_eq_left v];rfl
  have old:g.desk.s.g.role i=.plus:=by
    simp only [page,Desk.clip,Book.fold,ite_eq_right nt,ite_eq_right off] at l;exact l
  unfold Book.activeKey at off
  simp only [page,Desk.clip,Book.fold,ite_eq_right nt,Cutout.fuse,ite_eq_right off]
  exact live.room _ old

def edges := Cmd.both (Double.putAt 4 (.reg .outer) (.reg .hit))
  (Double.putAt 19 (.reg .outer) (.reg .ti))

theorem posted (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (prev:atReg ρ .hit g.root)
    (live:Relay.Live h N g.desk.s) (gate:Entry.Wired h g.desk.s):
    ∃z o,Exec h ρ edges o (29+59) ∧ Frame h z 8 4 ∧ Frame z o 8 19 ∧
      Relay.Live o N (page g).s ∧ Entry.Wired o (page g).s:=by
  have ss:Small b 8:=a.space.down (by decide)
  let z:=Relay.putKey h (stamp g) g.root
  let o:=WordRAM.put z .gram 8 19 (stamp g) g.bud
  have f:Frame h z 8 4:=Frame.id.put _ _
  have u:Frame z o 8 19:=Frame.id.put _ _
  have fit:=pageRoom key.small live
  obtain ⟨table,result⟩:=live.toTable.write (k:=stamp g) ss prev.small
  have front:Relay.Live z N (page g).s:=by
    refine ⟨table,?_,fit⟩
    intro i mi
    have val:=WordOrbit.Parent.folded (t:=g.tip) (d:=g.bud) (c:=g.fork) live.valid _ mi
    unfold WordOrbit.Parent.fold WordOrbit.Parent.line WordOrbit.Parent.set at val
    unfold Relay.parent
    rw [result _ (fit _ mi)]
    simp only [stamp,Nat.add_right_cancel_iff,s,Option.getD_some] at val ⊢;exact val
  refine ⟨z,o,.both
    (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read key) (var_read prev))
    (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read key) (var_read a.bud)),
    f,u,Relay.maintained front ss u (by decide),?_⟩
  intro i mi
  have e:=Entry.fold (t:=g.tip) (d:=g.bud) (c:=g.fork) gate _ mi
  unfold Entry.view o
  rw [read_put _ _ _ ss (a.space.down (by decide)) (fit _ mi) _ _ _ a.bud.fit]
  rw [f.gr 8 ss 19 (a.space.down (by decide)) (by decide)]
  simp only [Entry.assign,Entry.view] at e
  simp only [stamp,Nat.add_right_cancel_iff,true_and];exact e

#print axioms posted

def update := Cmd.both merge.op (.both paintAll edges)
def growth (N:Nat):=4+N*merge.rate+(4+N*rate+(29+59))

open WordRAM.Native.Consult.Track.Flow (Flags liftRole)
theorem updated (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (prev:atReg ρ .hit g.root) (slot:atReg ρ .old k)
    (valid:g.desk.LiveState sc) (fresh:g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud))
    (mask:∀i<N,get h .gram 7 k (dir i)=bit (g.mask i)) (prior:Flags h N g.desk)
    (forest:Double.Forest h N g):
    ∃o,Fees h ρ update o (growth N) ∧ Flags o N (page g) ∧
      (∀a,a≠.gram→ o a=h a) ∧ ∀p,Small b p→p≠8→∀j z,get o .gram p j z=get h .gram p j z:=by
  obtain ⟨t,v,ok⟩:=prior.role
  obtain ⟨y,⟨c₀,e₀,l₀⟩,u,data⟩:=Tint.change a.toConst a.len (setup a v forest)
  have ss:=a.space.down (show 8≤66 by decide)
  have intact (p:Nat) (hp:p≤19) (ne:p<15 ∨ 17<p) (j:Nat):
      get y .gram 8 p j=get h .gram 8 p j:=
    u.gr 8 ss p (a.space.down (by omega)) j (by omega)
  have role:Model y N (page g):=⟨_,data,folded valid fresh ok⟩
  have rows:tracks y 0 N (number g.desk):=fun i m=>(intact 0 (by decide) (by decide) _).trans (prior.rows i m)
  obtain ⟨p,⟨c₁,e₁,l₁⟩,f,rows'⟩:=paintLoop a s key slot (fun i m=>
    (u.gr 7 (ss.down (by decide)) _ slot.small _ (.inl (by decide))).trans (mask i m)) rows
  have keep (r:Nat) (hr:r≤19) (ne:r=4 ∨ r=19) (i:Nat):get p .gram 8 r i=get h .gram 8 r i:=
    (f.gr 8 ss _ (a.space.down (by omega)) (by omega) i).trans (intact _ hr (by omega) _)
  have live:Relay.Live p N g.desk.s:=by
    refine ⟨fun i m=>?_,?_,prior.active.room⟩
    · rw [keep _ (by decide) (by decide)];exact prior.active.toTable i m
    intro i mi;unfold Relay.parent Relay.key;rw [keep _ (by decide) (by decide)];exact prior.active.valid i mi
  have gate:Entry.Wired p g.desk.s:=by
    intro i m;unfold Entry.view;rw [keep _ (by decide) (by decide)];exact prior.gate i m
  obtain ⟨z,o,e₂,f₂,f₃,w,g'⟩:=posted a s key prev live gate
  have hold (r:Nat) (hr:r≤17) (ne:r≠4) (i:Nat):get o .gram 8 r i=get p .gram 8 r i:=by
    have sr:Small b r:=a.space.down (by omega)
    rw [f₃.gr 8 ss _ sr (by omega),f₂.gr 8 ss _ sr (by omega)]
  refine ⟨o,⟨_,.both e₀ (.both e₁ e₂),by unfold growth;omega⟩,
    ⟨fun i m=>(hold _ (by decide) (by decide) _).trans (rows' _ m),w,g',liftRole role ?_⟩,?_,?_⟩
  · intro l hl lu i
    rw [hold l lu (by omega),f.gr 8 ss _ (a.space.down (by omega)) (by omega)]
  · intro j ne;rw [f₃.other _ ne,f₂.other _ ne,f.other _ ne,u.other _ ne]
  intro l sl ne j k
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have r: get o .gram l (WordRAM.idx b j).val k=get h .gram l (WordRAM.idx b j).val k:=by
    rw [f₃.gr _ sl _ sj (.inl ne),f₂.gr _ sl _ sj (.inl ne),f.gr _ sl _ sj (.inl ne),u.gr _ sl _ sj k (.inl ne)]
  unfold get at r
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at r
  exact r
#print axioms updated
end Merge
end Tint
end WordRAM.Native.Low32.Chrono
