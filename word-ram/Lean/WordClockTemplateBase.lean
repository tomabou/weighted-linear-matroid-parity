import WordClockTemplateCore
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {stop leaf p q next parent blank one two:Nat}
def split (blank one two:Nat):List Code:=br 15 2 blank ++ (br 25 2 one ++ jump two)
def path (blank one two k i:Nat):Nat:=if k=0 then blank else if i=0 then one else two
structure Prepared (σ τ:State b f) (p q parent:Nat):Prop where
  parentKey:index τ 12=parent
  cell:index τ 20=p
  row:index τ 21=q
  leftNext:index τ 32=p+5
  rightNext:index τ 33=q+5
  keep:∀i,Small b i → shielded i → index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem slow (L:Lines b leaf (split blank one two) prog)
    (sm:Small b 33) (bound:Capped t n) (room:Small b n) (o:t 2=0):
    ∃q,Printed C I H prog σ t t leaf (path blank one two (t 15) (t 25)) q ∧ q≤3:=by
  unfold split at L
  obtain ⟨a,l⟩:=Foreign.Notify.segments L
  obtain ⟨b,c⟩:=Foreign.Notify.segments l
  have h:=select (C:=C) (I:=I) (H:=H) (σ:=σ) a (sm.down (by decide)) bound room
  rw [o] at h
  simp only [Nat.le_zero] at h
  unfold path
  by_cases nil:t 15=0
  · rw [ite_eq_left nil] at h ⊢
    exact ⟨1,h,by decide⟩
  rw [ite_eq_right nil] at h ⊢
  have g:=select (C:=C) (I:=I) (H:=H) (σ:=σ) b (sm.down (by decide)) bound room
  rw [o] at g
  simp only [Nat.le_zero] at g
  by_cases yes:t 25=0
  · rw [ite_eq_left yes] at g ⊢
    exact ⟨_,h.append g,by decide⟩
  rw [ite_eq_right yes] at g ⊢
  exact ⟨_,(h.append g).append (move c),by decide⟩

theorem leafReady (L:Core b pc stop leaf prog) (here:σ.pc.val=pc)
    (a:Stage (index σ) p q parent next 0 k)
    (nav:Lines b leaf (split blank one two) prog)
    (sm:Small b 33) (bound:Capped (index σ) n) (room:Small b (n+18))
    (z:Small b blank) (y:Small b one) (x:Small b two):
    ∃τ j, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤23 ∧
      τ.pc.val=path blank one two k (index σ 25) ∧ Prepared σ τ p q parent:=by
  obtain ⟨u,j,e,g,safe,h⟩:=enter (C:=C) (I:=I) (σ:=σ) (H:=H) L a sm bound room
  rw [ite_eq_left rfl] at e
  obtain ⟨i,m,c⟩:=slow (C:=C) (I:=I) (H:=H) (σ:=σ) nav sm safe room
    ((h.keep _ (by decide)).trans a.zero)
  rw [h.items,a.body,a.args.four,h.keep 25 (by decide)] at m
  let dst:=path blank one two k (index σ 25)
  have cap:Small b dst:=by unfold dst path;split <;>first | assumption | split<;>assumption
  have eq (i:Nat) (l:Small b i):index (view σ u dst) i=u i:=index_at l (room.down (safe _))
  unfold Printed at e;rw [reset here] at e
  refine ⟨_,_,e.append m,by omega,pc_val cap,⟨?_,?_,?_,?_,?_,?_,rfl,rfl⟩⟩
  · exact (eq 12 (sm.down (by decide))).trans (by rw [h.parent,a.body,a.args.one])
  · exact (eq 20 (sm.down (by decide))).trans ((h.keep _ (by decide)).trans a.start)
  · exact (eq 21 (sm.down (by decide))).trans ((h.keep _ (by decide)).trans a.body)
  · exact (eq 32 (sm.down (by decide))).trans (by rw [h.after,a.start])
  · exact (eq 33 sm).trans (by rw [h.back,a.body])
  intro i hi u
  exact (eq i hi).trans (h.keep _ (by unfold shielded at u;omega))

theorem leave (L:Core b pc stop leaf prog) (here:σ.pc.val=pc)
    (done:index σ 26≤index σ 20) (sm:Small b 33) (bound:Capped (index σ) n)
    (room:Small b n) (exit:Small b stop):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ τ.pc.val=stop ∧
      (∀i,Small b i→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have r:=select (C:=C) (I:=I) (σ:=σ) (H:=H) L.halt (sm.down (by decide)) bound room
  unfold Printed at r;rw [ite_eq_left done,reset here] at r
  exact ⟨_,r,pc_val exit,fun i si=>index_at si (room.down (bound i)),rfl,rfl⟩

#print axioms leafReady
#print axioms leave
end WordAudit.Clock.Template
