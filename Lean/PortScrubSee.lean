import PortScrubFetch

/-! The raw conditional writes match the abstract deck on every active
and inactive label, including all padded positions. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}

structure Opened (x y : Ctrl F P) : Prop where
  tag : y.index 14=x.index (x.index (x.index 18))
  prev : y.index 19=x.index (x.index (x.index 18)+1)
  gate : y.index 20=x.index (x.index (x.index 18)+2)
  tail : y.index 21=y.index 20+1
  tone : y.index 23=x.index (x.index 17+3)
  addr : y.index 29=x.index 17+2
  arc : 64≤y.index 19→y.index 25=x.index (y.index 19+1)
  tint : 64≤y.index 25→y.index 27=x.index (y.index 25+3)
  keep : ∀ i,i<13 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=22 ∨ i=28 ∨ 30<i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Decoded (x y : Ctrl F P) (M i : Nat) (f : Frontline F P) : Prop where
  parent : y.index 15=address f M i
  gate : y.index 20=f.desk.s.entry i
  addr : y.index 29=x.index 17+2
  keep : ∀ i,i<13 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=22 ∨ i=28 ∨ 30<i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem seeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (lo : 64≤x.index (x.index 18)) (high : 64≤x.index 17) :
    ∃ y,Runs sc u see x y 22 ∧ Opened x y := by
  obtain ⟨a,aa,f,tag,pr,ga,m,s,root⟩ := ownerRun sc u x lo
  obtain ⟨b,bb,g,t,ad,cl,one,ro⟩ := sideRun sc u a (by omega)
  obtain ⟨c,cc,h,pa⟩ := predRun sc u b
  obtain ⟨d,dd,k,co⟩ := toneRun sc u c
  have p : d.index 19=b.index 19 := (k.same _ (by decide)).trans (h.same _ (by decide))
  have q : d.index 25=c.index 25 := k.same _ (by decide)
  refine ⟨d,((aa.seq bb).seq cc).seq dd,?_,?_,?_,?_,?_,?_,?_,?_,?_ ,
    k.field.trans (h.field.trans (g.field.trans f.field)),
    k.val.trans (h.val.trans (g.val.trans f.val)),k.res.trans (h.res.trans (g.res.trans f.res))⟩
  · rw [k.same _ (by decide),h.same _ (by decide),g.same _ (by decide),tag]
  · rw [p,g.same _ (by decide),pr]
  · rw [k.same _ (by decide),h.same _ (by decide),g.same _ (by decide),ga]
  · rw [k.same _ (by decide),h.same _ (by decide),k.same 20 (by decide),h.same 20 (by decide),t,g.same _ (by decide)]
  · rw [k.same _ (by decide),h.same _ (by decide),cl,m,f.same _ (by omega)]
  · rw [k.same _ (by decide),h.same _ (by decide),ad,m]
  · intro l
    rw [q,p,pa (by omega),g.same _ (by omega),f.same _ (by omega)]
  · intro l
    rw [q,co (by omega),h.same _ (by omega),g.same _ (by omega),f.same _ (by omega)]
  intro i j
  rw [k.same i (by omega),h.same i (by omega)]
  rcases j with j|j|j|j|j|j|j
  · rw [g.same i (by omega),f.same i (by omega)]
  · subst i
    exact (g.same _ (by decide)).trans root
  · subst i;exact (g.same _ (by decide)).trans m
  · subst i;exact (g.same _ (by decide)).trans s
  · subst i;exact one.trans (f.same _ (by decide))
  · subst i;exact ro.trans (f.same _ (by decide))
  rw [g.same i (by omega),f.same i (by omega)]

theorem Opened.gateEq (h : Opened x y) (m : Map N T M x f)
    (slotAt : x.index 18=slot T i) (bound : i<N) : y.index 20=f.desk.s.entry i := by
  rw [h.gate,slotAt,m.slotAt i bound,m.ownerAt.gate _ (m.bounded i bound)]
  rfl

theorem Opened.evaluated (h : Opened x y) (a : Station sc u f h₀) (w : Within N f)
    (m : Map N T M x f) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N) :
    edge (y.index 23) (y.index 19) (y.index 14) (y.index 20) (y.index 25) (y.index 27)=address f M i := by
  have gate := h.gateEq m slotAt bound
  have pr := h.prev
  rw [slotAt,m.slotAt i bound,m.ownerAt.prev _ (m.bounded i bound)] at pr
  rw [h.tone,addr,m.tone i bound,pr,h.tag,slotAt,m.slotAt i bound,m.signedAt _ (m.bounded i bound),gate]
  refine rawEdge a (by omega) ?_
  intro j live prev
  have v := a.armed.ready.live
  have jb := w _ (v.live (v.book.parent _ _ live prev).1)
  rw [prev,pointer] at pr
  have t := h.arc (by rw [pr];unfold slot;omega)
  rw [pr,m.loc j jb] at t
  exact ⟨t,by rw [h.tint (by rw [t];unfold cell;omega),t,m.tone j jb]⟩

theorem examineRun (a : Station sc u f h₀) (w : Within N f)
    (m : Map N T M x f) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N)
    (zero : x.index 11=0) (one : x.index 22=1) :
    ∃ y,Runs sc u examine x y 35 ∧ Decoded x y M i f := by
  obtain ⟨y,r,g⟩ := seeRun sc u x (by rw [slotAt,m.slotAt i bound];unfold owner;omega)
    (by rw [addr];unfold cell;omega)
  have h := confirmRun sc u y ((g.keep _ (by decide)).trans zero)
    ((g.keep _ (by decide)).trans one) g.tail
  rw [g.evaluated a w m lo high slotAt addr bound] at h
  refine ⟨_,r.seq h,set_eq _ _ _,g.gateEq m slotAt bound,g.addr,?_,g.field,g.val,g.res⟩
  exact fun i l=>(set_ne _ _ (by omega)).trans (g.keep i l)

#print axioms seeRun
#print axioms Opened.gateEq
#print axioms Opened.evaluated
#print axioms examineRun

end PortScrub
