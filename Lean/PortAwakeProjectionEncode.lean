import PortAwakeProjectionRead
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
open PortOwnerView (AwakeView reshape)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {g : Frontline F P}

variable {o : Frontline F P}
theorem examineAwakeView (a : Station sc u f h₀) (w : Within N f)
    (view : AwakeView f.desk o.desk f.mark o.mark)
    (m : Map N T M x o) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N)
    (zero : x.index 11=0) (one : x.index 22=1) :
    ∃ y,Runs sc u examine x y 35 ∧ Decoded x y M i o := by
  obtain ⟨y,r,g⟩ := seeRun sc u x (by rw [slotAt,m.slotAt i bound];unfold owner;omega)
    (by rw [addr];unfold cell;omega)
  have h := confirmRun sc u y ((g.keep _ (by decide)).trans zero)
    ((g.keep _ (by decide)).trans one) g.tail
  rw [g.evaluatedAwakeView a w view m lo high slotAt addr bound] at h
  refine ⟨_,r.seq h,set_eq _ _ _,g.gateEq m slotAt bound,g.addr,?_,g.field,g.val,g.res⟩
  exact fun i l=>(set_ne _ _ (by omega)).trans (g.keep i l)
theorem stampAwakeView (a : Station sc u f h₀) (w : Within N f)
    (view : AwakeView f.desk o.desk f.mark o.mark)
    (m : Map N T M x o) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N)
    (zero : x.index 11=0) (one : x.index 22=1) :
    ∃ y,Runs sc u stamp x y 44 ∧ Stamped x y M i o := by
  obtain ⟨v,step,g⟩ := examineAwakeView a w view m lo high slotAt addr bound zero one
  have d := (g.keep 17 (by decide)).trans addr
  have e := g.addr
  rw [addr] at e
  have lower : 64≤cell M i := by unfold cell;omega
  obtain ⟨z,run,h,k,keep,fl,vl,rs⟩ := markPairRun sc u v (by omega) (by omega)
  rw [d,g.parent] at h
  rw [e,g.gate] at k
  rw [d,e] at keep
  obtain ⟨y,good,j₁,j₂,j₃,k',f',v',r'⟩ := slideRun sc u z
  refine ⟨y,(step.seq run).seq good,(k' _ (by omega) (by omega) (by omega)).trans h,
    (k' _ (by omega) (by omega) (by omega)).trans k,?_,?_,?_,?_,
    f'.trans (fl.trans g.field),v'.trans (vl.trans g.val),r'.trans (rs.trans g.res)⟩
  · rw [j₁,keep _ (by omega) (by omega),g.keep _ (by decide)]
  · rw [j₂,keep _ (by omega) (by omega),g.keep _ (by decide)]
  · rw [j₃,keep _ (by omega) (by omega),g.keep _ (by decide)]
  intro j l m n
  exact (k' j (by omega) (by omega) (by omega)).trans ((keep j m n).trans (g.keep j (by omega)))
theorem encodeAwakeView (a : Station sc u f h₀) (w : Within N f)
    (view : AwakeView f.desk o.desk f.mark o.mark)
    (m : Map N T (workBase T N) x o) (lo : 64≤T)
    (size : x.index 1=N) (root : x.index 28=T) (base : x.index 16=workBase T N) :
    ∃ y,Runs sc u encodeAll x y (46*N+6) ∧ Printed N T (workBase T N) N x y o := by
  have high : 64≤workBase T N := by unfold workBase;omega
  have fr : Untouched x (after sc x beginStamp) 10 36 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i l
    simp only [beginStamp,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have start : Printed N T (workBase T N) 0 x (after sc x beginStamp) o := by
    refine ⟨Surround.ofLow fr,m.copy ?_ ?_ ?_,fun _ h=>by omega,root,base,size,rfl,
      base,root,rfl,rfl⟩
    · exact fun _ l _=>fr.same _ (by omega)
    · exact fun _ _=>fr.same _ (by unfold cell;omega)
    exact fun _ _=>fr.same _ (by unfold cell;omega)
  obtain ⟨y,r,p⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 10)
    (body:=stamp) (k:=44) (fun i y=>Printed N T (workBase T N) i x y o) start
    (fun i l y h=>by
      obtain ⟨z,run,d⟩ := stampAwakeView a w view h.map lo high h.src h.ptr l h.zero h.one
      refine ⟨?_,z,run,h.next lo l d⟩
      rw [test,h.step,h.size];omega)
    (fun _ h=>by rw [test,h.step,h.size];omega)
  exact ⟨y,((straight sc u x beginStamp).seq r).mono (by change 5+_≤_;omega),p⟩

theorem Printed.sheetAwakeView (p : Printed N T M N x y o)
    (view : AwakeView f.desk o.desk f.mark o.mark)
    (a : Station sc u f h₀) (w : Within N f) : Sheet N M y (deck f (order f)) := by
  refine ⟨p.map.name,?_,?_⟩
  · intro e h
    obtain ⟨eq,act⟩ := PortCue.cardMem h
    have valid := (inputDAG a w).legal _ h
    obtain ⟨b,c⟩ := p.printed _ valid.2.2
    refine ⟨b.trans (by rw [address,sameAwakeStage a view,act]),c.trans ?_,(p.map.tone _ valid.2.2).trans ((awakeSideEq view _).trans (tagSide h))⟩
    exact (view.awakeEntry (a.armed.ready.live.live (stageEq.mp act).1.1) (stageEq.mp act).1.1).trans (congrArg Cue.donor eq).symm
  intro i hi off
  rw [(p.printed i hi).1,address,sameAwakeStage a view]
  cases e : stage f i with
  | none=>rfl
  | some j=>
    have live := a.armed.ready.live.live (stageEq.mp e).1.1
    have here := (scheduling f).2.mem_iff.mpr live
    exact False.elim (off _ (listed here e) rfl)


#print axioms examineAwakeView
#print axioms stampAwakeView
#print axioms encodeAwakeView
#print axioms Printed.sheetAwakeView

end PortScrub
