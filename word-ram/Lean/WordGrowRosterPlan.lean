import WordGiftCriterion
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary
open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (plus mult scaleN count baseP reals high sheet prepared Crossed moved)
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {b D N n k i j r z:Nat} {H G J:File b} {e e₁ e₂:Expr}

structure Labels where
  top:Nat
  basis:Nat
  nonbasis:Nat
  old:Nat
  fresh:Nat
  removeR:Nat
  removeC:Nat
  slotR:Nat
  slotC:Nat
  parent:Nat
  tip:Nat
  left:Bool

namespace Labels
def hot (l:Labels):Prop:=l.old=l.fresh
instance (l:Labels):Decidable l.hot:=inferInstanceAs (Decidable (l.old=l.fresh))
def row (l:Labels):Nat:=if l.left then l.tip else l.tip+1
def col (l:Labels):Nat:=if l.left then l.tip+1 else l.tip
def newR (l:Labels) (D N:Nat):Nat:=if l.hot then Pane.address D N l.top else D+14*N
def newC (l:Labels) (D N:Nat):Nat:=if l.hot then Pane.address D N (l.top+1) else D+14*N
def arr (l:Labels) (D N:Nat):Nat→Nat
  | 10=>D+15*N
  | 11=>D+48*N
  | 12=>D+15*N+l.basis
  | 13=>D+15*N+l.basis+l.old
  | 14=>D+15*N+l.basis+l.old+l.nonbasis
  | 15=>D+15*N+l.basis+l.old+l.nonbasis+l.old
  | 17=>Pane.address D N l.slotR
  | 18=>Pane.address D N l.slotC
  | 19=>l.newR D N
  | 20=>l.newC D N
  | _=>D+14*N

def tail (l:Labels) (D N:Nat):Nat→Nat
  | 12=>Pane.key D N l.row
  | 13=>Pane.key D N l.col
  | _=>l.top
end Labels

structure Source (h:Mem b) (l:Labels):Prop where
  top:get h .gram 13 0 6=l.top
  basis:get h .gram 13 0 7=l.basis
  reals:get h .gram 13 0 8=(l.basis+l.nonbasis:Nat)
  old:get h .gram 27 31 0=l.old
  fresh:get h .gram 5 0 9=l.fresh
  row:get h .gram 27 31 1=l.removeR
  col:get h .gram 27 31 2=l.removeC
  slotR:get h .gram 27 13 l.removeR=l.slotR
  slotC:get h .gram 27 13 l.removeC=l.slotC
  parent:get h .gram 27 31 3=l.parent
  tip:get h .gram 27 31 5=l.tip
  side:get h .gram 8 14 l.parent=if l.left then 0 else 1

structure FitsN (l:Labels) (N:Nat):Prop where
  counts:l.basis+l.nonbasis+l.old+l.old≤N
  new:l.fresh≤N
  top:l.top+2≤N
  row:l.slotR<N
  col:l.slotC<N
  tip:l.tip+1≤N

def saved (i:Nat):Expr:=.load .gram (lit 27) (lit 31) (lit i)
def lookup (i:Nat):Expr:=.load .gram (lit 27) (lit 13) (saved i)
def retired (i:Nat):Expr:=.add (.reg .inner) (.mul (lit 3) (lookup i))
def compass:Expr:=.load .gram (lit 8) (lit 14) (saved 3)
def rowLabel:Expr:=.test compass (saved 5) (.add (saved 5) (.reg .labels))
def colLabel:Expr:=.test compass (.add (saved 5) (.reg .labels)) (saved 5)
def active (e:Expr):Expr:=.test (.add (saved 0) (.mul (.reg .scale) Consult.Track.Flow.Fuse.Stage.count)) e (scaleN 3)
def scratchAt:Expr:=.add (scaleN 32) (.mul (lit 5) (.reg .outer))
def loadFirst:List Bank.Cmd:=[
  ⟨10,true,scaleN 4⟩,⟨11,true,scratchAt⟩,
  ⟨12,true,.add (scaleN 4) baseP⟩,⟨13,true,.add (scaleN 4) (.add baseP (saved 0))⟩,
  ⟨14,true,.add (scaleN 4) (.add reals (saved 0))⟩,
  ⟨15,true,.add (scaleN 4) (.add reals (.add (saved 0) (saved 0)))⟩,
  ⟨17,true,retired 1⟩,⟨18,true,retired 2⟩,⟨19,true,active sheet⟩,
  ⟨20,true,active (.add sheet (lit 3))⟩,⟨24,true,scaleN 3⟩]
def loadLast:List Bank.Cmd:=[
  ⟨12,true,.add (scaleN 3) rowLabel⟩,⟨13,true,.add (scaleN 3) colLabel⟩,
  ⟨14,false,high⟩]

variable {l:Labels}

structure Stage (H:File b) (D N:Nat) (l:Labels):Prop where
  data:Source H.main l
  fixed:Const H.env
  stride:atReg H.env .outer N
  origin:atReg H.env .inner (D+11*N:Nat)

theorem stage (src:Source H.main l) (c:Const H.env) (sm:Small b (D+49*N)):
    Stage (Consult.Track.Flow.Fuse.Stage.prepared H D N) D N l:=by
  have e:=moved (H:=H) (D:=D) (N:=N)
  refine ⟨src,e.const c,WordBootGate.ownEnv _ _ (nat_fits (sm.down (by omega))),?_⟩
  have own:=WordBootGate.ownEnv H .inner (nat_fits (sm.down (show D+11*N≤_ by omega)))
  unfold Consult.Track.Flow.Fuse.Stage.prepared atReg
  rw [WordBootGate.sameEnv _ (by decide : Reg.inner≠.outer)]
  exact own

theorem Stage.hold (v:Stage H D N l) (h:Hold H G):Stage G D N l:=by
  refine ⟨by rw [h.main];exact v.data,h.keep v.fixed,?_,?_⟩
  · unfold atReg;rw [h.same _ (by decide)];exact v.stride
  unfold atReg;rw [h.same _ (by decide)];exact v.origin

theorem literal (c:Const H.env) (le:i≤32):Ask H (lit i) i:=by
  intro G f
  refine .raw ((f.keep c).literal _ (by omega)) ?_
  unfold lit
  generalize (i:Int).natAbs=q
  induction q with
  | zero=>exact Nat.le_refl _
  | succ q ih=>rw [WordWide.multiple,load,load];omega

theorem add (h:Ask H e₁ i) (g:Ask H e₂ j) (sm:Small b (i+j)):
    Ask H (.add e₁ e₂) (i+j):=fun _ f=>plus (h _ f) (g _ f) sm

theorem times (h:Ask H e₁ i) (g:Ask H e₂ j) (sm:Small b (i*j)):
    Ask H (.mul e₁ e₂) (i*j):=fun _ f=>mult (h _ f) (g _ f) sm

theorem Stage.size (v:Stage H D N l):Ask H (.reg .outer) N:=by
  intro G h;exact .reg (v.hold h).stride

theorem Stage.base (v:Stage H D N l):Ask H (.reg .inner) (D+11*N):=by
  intro G h;exact .reg (v.hold h).origin

theorem Stage.scale (v:Stage H D N l) (h:i≤32) (sm:Small b (D+49*N)):
    Ask H (scaleN i) (D+11*N+i*N):=
  add v.base (times (literal v.fixed h) v.size (sm.down (Nat.le_trans
    (Nat.mul_le_mul_right N h) (by omega)))) (sm.down (by have:=Nat.mul_le_mul_right N h;omega))

#print axioms Stage.scale
end WordAudit.Foreign.Weave.Roster
