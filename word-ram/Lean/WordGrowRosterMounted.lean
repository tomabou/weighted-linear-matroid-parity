import WordGrowRosterAt
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open Probe (Lines)
open StencilPort (header)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (Crossed moved)
open FieldCPU.Repair.Reseat (At)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n k N D w:Nat}
  {C:Codec F f} {I:InputROM b f} {H J:File b} {u:Input F P} {T:TensorBlocks.Table}
  {Y X:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code}
  {B D₀ N₀ E:List Nat} {l:Labels} {a:RollKernel.Recipe .rect (2*k) (4*k+1)}

open PortBill (physical)
open FiveBound (width)

theorem Intake.sizeOld (p:Intake X l D N B D₀ N₀ E) (s:FitsN l N):
    (B++D₀++N₀++E).length≤N:=by
  simp only [List.length_append,p.basis,p.nonbasis,p.old,p.other]
  have:=s.counts;omega

theorem Intake.setup (p:Intake X l D N B D₀ N₀ E)
    (w:∀c∈loadFirst,Y.ix c.dst=l.arr D N c.dst):
    Setup Y.ix (D+15*N) (D+48*N) (D+14*N) B D₀ N₀ E
      (Pane.address D N l.slotR) (Pane.address D N l.slotC) (l.newR D N) (l.newC D N):=by
  simp only [loadFirst,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at w
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩:=w
  constructor <;> first | assumption | simp only [p.basis,p.nonbasis,p.old,p.other]; assumption

theorem Intake.started (p:Intake X l D N B D₀ N₀ E) (lo:26<D)
    (fc:∀i,(i<10∨26<i)→Y.ix i=X.ix i):
    Fetch Y.ix (D+15*N) (B++D₀++N₀++E):=by
  intro i x h
  rw [fc _ (by omega)]
  exact p.ready i x h

theorem Intake.complete {Z A:RollCode.Tape F} (p:Intake X l D N B D₀ N₀ E) (lo:26<D)
    (fc:∀i,(i<10∨26<i)→A.ix i=X.ix i)
    (cfg:Setup A.ix (D+15*N) (D+48*N) (D+14*N) B D₀ N₀ E
      (Pane.address D N l.slotR) (Pane.address D N l.slotC) (l.newR D N) (l.newC D N))
    (post:Packed A.ix Z.ix (D+15*N) (D+48*N) (l.out D N B D₀ N₀ E))
    (next:∀i,(∀c∈loadLast,i≠c.dst)→Y.ix i=Z.ix i)
    (done:∀c∈loadLast,Y.ix c.dst=l.tail D N c.dst)
    (mem:Y.mem=X.mem) (aa:A.ix 16=D+11*N):
    Complete X Y l D N (l.out D N B D₀ N₀ E):=by
  have fixed (i:Nat) (ui:15≤i):Y.ix i=Z.ix i:=by
    apply next
    intro c h; simp only [loadLast,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> dsimp <;>omega
  have same (i:Nat) (low:15≤i) (ss:side i) (up:i≤26): Y.ix i=A.ix i:=
    (fixed _ low).trans (post.frame _ ss (by omega) (by omega))
  simp only [loadLast,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at done
  refine ⟨?_,done.1,done.2.1,done.2.2,?_,?_,?_,?_,?_,?_,?_,?_,mem,?_⟩
  · intro j x h;rw [fixed _ (by omega)];exact post.list _ _ h
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans aa
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans cfg.retR
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans cfg.retC
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans cfg.newR
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans cfg.newC
  · exact (fixed _ (by decide)).trans post.orig
  · exact (same _ (by decide) (by unfold side;decide) (by decide)).trans cfg.skip
  · exact (fixed _ (by decide)).trans post.finish
  intro i si old other
  have sz:=p.size
  rw [next i (by intro c h; simp only [loadLast,List.mem_cons,List.not_mem_nil,or_false] at h
                 rcases h with rfl|rfl|rfl <;> dsimp <;>omega),
      post.frame _ (by unfold side;omega) (by omega) (by omega),fc i si]

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
theorem installed
    (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:At pc (rosterAt a.tab pc) prog)
    (start:Start prog u (pack G X pc) n)
    (old:Buffer a.tab S (physical u.n) (FiveBound.width u.n) D X)
    (hd:header a.tab+5≤D) (hi:D+49*physical u.n≤X.ix (header a.tab+1))
    (cap:Small b (room n (physical u.n))) (endAt:pc+258≤n)
    (fixed:Const H.env) (src:Source H.main l) (fits:FitsN l (physical u.n))
    (p:Intake X l D (physical u.n) B D₀ N₀ E):
    ∃Y J j,Run C I prog (state C H (pack G X pc))
        (.step (state C J (pack G Y (pc+258)))) j ∧ j≤amount (physical u.n) ∧
        Start prog u (pack G Y (pc+258)) (room n (physical u.n)) ∧
        Buffer a.tab S (physical u.n) (FiveBound.width u.n) D Y ∧ Crossed H J ∧
        Complete X Y l D (physical u.n) (l.out D (physical u.n) B D₀ N₀ E):=by
  let N:=physical u.n
  have high:X.ix (header a.tab+1)≤n:=start.moves.2 _
  have low:=StencilQuiet.low a.tab
  have lo:26<D:=by omega
  have bound:D+49*N≤n:=Nat.le_trans hi high
  have oldCap:Small b (n+cursorFee N):=cap.down (Nat.le_add_right _ _)
  obtain ⟨loc₀,loc₁,loc₂,loc₃⟩:=sites site (oldCap.down (by omega))
  obtain ⟨V,i,run₀,fee₀,st₀,buf₀,mem₀,ix₀,kept₀⟩:=
    anchorRun C I H loc₀ start old lo hi (Nat.le_trans hd (by omega)) oldCap (by omega)
  have m:=stage src fixed (oldCap.down (show D+49*N≤_ by omega))
  have plan:=mainPlan m fits (by omega) oldCap
  have len₁:∀c∈loadFirst,10≤c.dst∧c.dst<27:=by simp [loadFirst]
  obtain ⟨A,J,i₁,run₁,fee₁,hold₁,st₁,buf₁,mem₁,kept₁,first⟩:=
    Bank.fill (a:=a) C I loc₁ plan m.fixed len₁ ix₀ st₀ buf₀
      (by change pc+66+77+1≤_;omega) oldCap
  have fc (i:Nat) (si:i<10∨26<i):A.ix i=X.ix i:=
    (kept₁ i (by intro d h;have:=len₁ d h;omega)).trans (kept₀ i (by omega) (by omega))
  have aa:A.ix 16=D+11*N:=by
    rw [kept₁ _ (by simp [loadFirst]),ix₀]
  have ha:D+49*N≤A.ix (header a.tab+1):=by rw [fc _ (by omega)];exact hi
  have cfg:=p.setup first
  obtain ⟨Z,i₂,run₂,fee₂,st₂,buf₂,mem₂,post⟩:=
    rebuild C I J loc₂ st₁ buf₁ lo ha cap (by omega) cfg (p.started lo fc) (p.sizeOld fits)
      p.valid p.size
  have zz:Z.ix 16=D+11*N:=(post.frame _ (by unfold side;decide) (by omega) (by omega)).trans aa
  have mk:=m.hold hold₁
  have tailPlan:=finalPlan mk fits (Nat.le_trans bound (by unfold room;omega)) cap
  obtain ⟨Y,L,i₃,run₃,fee₃,hold₃,st₃,buf₃,mem₃,kept₃,last⟩:=
    Bank.fill (a:=a) C I loc₃ tailPlan mk.fixed (by simp [loadLast]) zz st₂ buf₂
      (by change pc+236+21+1≤_;unfold room;omega) cap
  have tail:Crossed H L:=moved.chain ((Crossed.hold hold₁).chain (Crossed.hold hold₃))
  refine ⟨Y,L,_,((run₀.append run₁).append run₂).append run₃,?_,st₃,buf₃,tail,
    p.complete lo fc cfg post kept₃ last (mem₃.trans (mem₂.trans (mem₁.trans mem₀))) aa⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add fee₀ fee₁) fee₂) fee₃) (charged _)

#print axioms installed
end WordAudit.Foreign.Weave.Roster
