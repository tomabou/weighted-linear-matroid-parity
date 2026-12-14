import PortChartRecutStrip
import PortChartRecutPair
import PortStripsFence
namespace PortStrips.Recede
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open PortChart.Replay (Untouched hop hopRun jumped)
open PeelArray (Block)
open ForestLine.Executable (Desk Shelf)
open PortRefresh (Plan)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:Table} {u:Input F P} {x y z:Ctrl F P} {sc:Scalars P}
  {r p q i j h l k n N R S T W :Nat} {xs ys zs:List Nat}
  {a b:Desk F P} {rr:PortRoster.Roster}


def collapse (t:Table) := (identify t ;;ₚ eraseOne 1) ;;ₚ eraseOne 3
def collapseFee (n:Nat) := 500*physical n+200

structure Changed (n R:Nat) (x y:Ctrl F P):Prop where
  keep:∀i,i<10∨21<i→i≠36→i<base n R∨output n R≤i→y.index i=x.index i
  field:y.field=x.field
  val:y.value=x.value
  res:y.result=x.result

theorem Changed.fence (h:Changed n R x y) : Fence n R x y:=
  ⟨fun i l m=>h.keep i (by omega) (by omega) (by unfold output;unfold stop at m;omega),
    h.val,fun i _=>congrFun h.field i,h.res⟩

theorem collapseRun (sc:Scalars P) (old:Board t u R a x) (plan:Plan t u R x rr b)
    (lo:128≤R) (want:x.index 34=2*j∨x.index 34=2*j+1) (room:2*j+1<physical u.n)
    (D:Loss (2*j) a.shelf.D b.shelf.D) (E:Loss (2*j) a.shelf.E b.shelf.E)
    (B:b.shelf.B=a.shelf.B) (N₀:b.shelf.N=a.shelf.N) :
    ∃y,Runs sc u (collapse t) x y (collapseFee u.n) ∧ Changed u.n R x y ∧ Board t u R b y:=by
  obtain ⟨v,first,f,g,d,e,ptr⟩:=identifyRun sc plan.space plan.arena plan.size want room
  have pos:=old.pos
  have low:128≤base u.n R:=by unfold base;omega
  have b₀:Board t u R a v:=old.copy (fun i l _=>f.same _ (by omega))
  obtain ⟨z,next,p,D'⟩:=restoreRun sc b₀.D D lo pos (by decide) ptr d e
  have e₀:=p.other pos lo (by decide) (by decide) (by decide) b₀.E
  obtain ⟨y,last,q,E'⟩:=restoreRun sc e₀ E lo pos (by decide)
    ((p.still pos (by decide) 36 (by decide) (.inl (by omega))).trans ptr)
    ((p.still pos (by decide) 12 (by decide) (.inl (by omega))).trans d)
    ((p.still pos (by decide) 13 (by decide) (.inl (by omega))).trans e)
  refine ⟨_,((first.seq next).seq last).mono (by unfold collapseFee;omega),
    ⟨?_,q.field.trans (p.field.trans f.field),q.val.trans (p.val.trans f.val),
      q.res.trans (p.res.trans f.res)⟩,pos,?_,
    q.other pos lo (by decide) (by decide) (by decide) D',?_,E',?_,?_⟩
  · intro i h ne out
    rw [q.still pos (by decide) i (by omega) out,p.still pos (by decide) i (by omega) out]
    rcases h with lt|gt
    · exact f.same _ (.inl lt)
    exact g i gt ne
  · rw [B]
    exact q.other pos lo (by decide) (by decide) (by decide)
      (p.other pos lo (by decide) (by decide) (by decide) b₀.B)
  · rw [N₀]
    exact q.other pos lo (by decide) (by decide) (by decide)
      (p.other pos lo (by decide) (by decide) (by decide) b₀.N)
  · exact (q.last (l:=1) pos lo (by decide) (by decide)).trans
      ((p.last (l:=1) pos lo (by decide) (by decide)).trans b₀.rows)
  exact (q.last (l:=3) pos lo (by decide) (by decide)).trans
    ((p.last (l:=3) pos lo (by decide) (by decide)).trans b₀.cols)

#print axioms Changed.fence
#print axioms collapseRun
end PortStrips.Recede
