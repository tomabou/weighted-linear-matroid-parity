import WordClockRestartReindex
import WordFieldRestartArrival
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRelative.Source (Reach contactAt after cycle)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open RollCode (Tape pack)
open RollKernel (Recipe)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Stowed)
open WordRAM.Native.Consult.Track.Flow (Hold)
open Count (readCounts targets)
open WordRAM.Native.Consult.Track.Flow.Bank (series price)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes initial)
open PortController (grand)
open WordAudit.Clock.Agenda
open PortChart (tape)
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f n dest l R w K : Nat} {X : Ctrl F P} {H : File b} {C : Codec F f} {S : FiveStore.Store F}
local notation "NN" => physical u.n
local notation "XX" => (after c)

open ContactSeed.CopyMap (History)
open Gift.Restore (highRows highWidth)
open WordRAM.Native.Bias.Account.Rise (beginAt)
open WordAudit.Clock.Agenda.Send (Arrival)
open WordBootAuxCPU (jumpAt)

def rearm (T:TensorBlocks.Table) (front:List Code) (ret:Nat):List Code:=
  (stage T front++signed)++[.ordinary (.jump ret)]
def outgoing (T:TensorBlocks.Table) (u:Input F P):=
  due T u+(259+132*physical u.n+1)
theorem rearm_eq (T:TensorBlocks.Table) (front back:List Code) (ret:Nat):
    rearm T front ret++back=imageAt T front (signed++(.ordinary (.jump ret))::back):=by
  simp only [rearm,imageAt,List.append_assoc,List.cons_append,List.nil_append]

theorem loopBack (a:Recipe .rect (2*l) (4*l+1)) (weights:Ix b→Word b)
    (front back:List Code) (ret:Nat)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (live:Live a.tab u S X)
    (fresh:ContactSeed.Returning.Fresh sc u c H (highRows u) (highWidth u) K)
    (deck:Stowed a.tab X c (Alumni.room a.tab u) (Alumni.block a.tab u))
    (agree:StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols)
    (old:History H.main (after c).book NN) (table:Low32.Chrono.Relay.Table H.main)
    (blank:X.result=[])
    (pre:Start (rearm a.tab front ret++back) u (jump X front.length) n)
    (len:(rearm a.tab front ret++back).length≤n) (target:ret≤n)
    (wide:Small b (n+due a.tab u)):
    let prog:=rearm a.tab front ret++back
    ∃Z j,Run C ⟨image b C u,weights⟩ prog (state C H (jump X front.length)) (.step Z) j ∧
      j≤outgoing a.tab u ∧
      Arrival C prog a.tab sc u ret K XX Z (beginAt c) (n+due a.tab u) ∧
      beginAt c≤46*grand u+2:=by
  intro prog
  let I:InputROM b f:=⟨image b C u,weights⟩
  let suffix₀:List Code:=.ordinary (.jump ret)::back
  let q:=(stage a.tab front).length
  have qb:q+3≤n:=by
    unfold q
    rw [List.length_append,rearm,List.length_append,List.length_append] at len
    change (stage a.tab front).length+2+1+back.length≤n at len
    omega
  have afterEn:=en.reenter busy
  rw [rearm_eq] at pre
  obtain ⟨Y,G,k,run,cost₀,buf,model,start,dir,atlas,s,prepared,gm,_,terms,ti,tj,high,_,res⟩:=
    align (C:=C) a weights front (signed++suffix₀) en.legal en.reached afterEn.reached live fresh
      deck agree pre (show q≤n by omega) wide
  have eq:prog=imageAt a.tab front (signed++suffix₀):=rearm_eq _ _ _ _
  rw [←eq] at run start
  have fit:Small b (q+2):=wide.down (by omega)
  obtain ⟨A,j,writes,pay,parents,wire,numbers,frame⟩:=
    signedAt (C:=C) (H:=G) (I:=I) (σ:=lower b C Y) (T:=a.tab) (c:=c)
      (stage a.tab front) suffix₀ en.legal afterEn.reached prepared
      (by rw [gm];exact table) terms ti tj (fit.down (by omega))
  have codeEq:prog=stage a.tab front++signed++suffix₀:=by
    unfold prog rearm;rw [List.append_assoc];rfl
  rw [←codeEq] at writes
  have last:prog.getD (q+2) (.ordinary .abort)=.ordinary (.jump ret):=by
    have h:=WordBootCell.embedded (stage a.tab front++signed) [.ordinary (.jump ret)] back 0 (show 0<1 by decide)
    rw [List.length_append] at h
    exact h
  have hop:=jumpAt (C:=C) (σ:=lower b C Y) (H:={G with main:=A}) (I:=I) fit last
  have loop:Run C I prog (state C G (jump Y q)) (.step (state C {G with main:=A} (jump Y ret))) (j+1):=
    writes.append (.one hop)
  have stage₁:Start prog u (pack Y (tape Y) ret) (n+due a.tab u):=
    Consult.Track.startAt (x:=Y) (X:=tape Y) (pc:=q) start (Nat.le_refl _) (target.trans (Nat.le_add_right _ _))
  have hist:History G.main (after c).book NN:=by rw [gm];exact old
  have room:directory a.tab u.n+NN*NN≤Y.index (header a.tab+1):=by
    have le:directory a.tab u.n+NN*9≤X.index (header a.tab+1):=live.directory.eligible.2.1
    exact (Nat.add_le_add_right (show directory a.tab u.n≤X.index (header a.tab+1) by omega) _).trans high
  have full:NN+1≤n:=by
    obtain ⟨pos,wideN,_⟩:=WordAudit.sizes en.legal
    have le:directory a.tab u.n+NN*9≤X.index (header a.tab+1):=live.directory.eligible.2.1
    have cap:X.index (header a.tab+1)≤n:=pre.moves.2 _
    omega
  have actual:Shelf.Atlas (lower b C (pack Y (tape Y) ret)) (directory a.tab u.n) NN (grand u):=
    ⟨atlas.okay,atlas.small,atlas.room,atlas.data⟩
  obtain ⟨accept,lim⟩:=arrival (T:=a.tab) (C:=C) (c:=c) afterEn prepared hist frame
    (wide.down (full.trans (Nat.le_add_right _ _))) parents wire numbers model dir s buf stage₁
    actual (res.trans blank) (len.trans (Nat.le_add_right _ _)) room
  exact ⟨_,_,run.append loop,Nat.add_le_add cost₀ (Nat.add_le_add_right pay 1),accept,lim⟩

#print axioms loopBack
end WordRAM.FieldCPU.Restart

