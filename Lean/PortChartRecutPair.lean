import PortStripsMount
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

def nextPair : List Atom := [.inc 12,.inc 12,.inc 13,.inc 13]
def countPair := loop (.le 34 13) (block nextPair)
def identify (t:Table) := ((PortRole.recover t ;;ₚ hop 36 1 32) ;;ₚ
  block [.lit 12 0,.lit 13 1]) ;;ₚ countPair

theorem countPairRun (sc:Scalars P) (u:Input F P) (n:Nat)
    (a:x.index 12=2*i) (b:x.index 13=2*i+1)
    (want:x.index 34=2*(i+n) ∨ x.index 34=2*(i+n)+1) :
    ∃y,Runs sc u countPair x y (6*n+1) ∧ Untouched x y 12 13 ∧
      y.index 12=2*(i+n) ∧ y.index 13=2*(i+n)+1:=by
  induction n generalizing i x with
  | zero =>
    have stop:test x (.le 34 13):=by rw [test];omega
    exact ⟨_,Runs.stop sc u stop _,⟨fun _ _=>rfl,rfl,rfl,rfl⟩,a,b⟩
  | succ n ih =>
    have go:¬test x (.le 34 13):=by rw [test];omega
    let v:=after sc x nextPair
    have first:v.index 12=2*(i+1):=by change x.index 12+1+1=_;omega
    have last:v.index 13=2*(i+1)+1:=by change x.index 13+1+1=_;omega
    have eq:v.index 34=x.index 34:=rfl
    obtain ⟨y,run,h,p,q⟩:=ih first last (by omega)
    have step:Runs sc u (block nextPair) x v 4:=straight sc u x _
    refine ⟨y,(Runs.again go step run).mono (by omega),⟨?_,h.field,h.val,h.res⟩,
      by omega,by omega⟩
    intro j l
    rw [h.same _ l]
    simp only [v,nextPair,after,act];repeat rw [set_ne _ _ (by omega)]

theorem identifyRun (sc:Scalars P) (sp:PortFreshBank.Space t u x) (ar:PortScanArena.Arena t u R x)
    (size:x.index 1=physical u.n) (want:x.index 34=2*j ∨ x.index 34=2*j+1)
    (room:2*j+1<physical u.n):
    ∃ y,Runs sc u (identify t) x y (160*physical u.n+44) ∧ Untouched x y 10 36 ∧
      (∀i,21<i→i≠36→y.index i=x.index i) ∧ y.index 12=2*j ∧ y.index 13=2*j+1 ∧
      y.index 36=base u.n R:=by
  obtain ⟨v,run,f,g,k⟩:=PortRole.recoverRun sc sp
  let b:=jumped v 36 32 (physical u.n)
  let c:=after sc b [.lit 12 0,.lit 13 1]
  have h:=hopRun sc u v 36 1 32 (by decide) (by decide) (by decide)
  rw [(f.same 1 (by decide)).trans size] at h
  have b₀:b.index 36=base u.n R:=by
    change v.index 36+physical u.n*32=_
    rw [g,ar.first,Nat.mul_comm,base]
  have z:c.index 34=x.index 34:=k _ (by decide) (by decide)
  have now:c.index 34=2*(0+j) ∨ c.index 34=2*(0+j)+1:=by rw [z,Nat.zero_add];exact want
  obtain ⟨y,e,p,l,r⟩:=countPairRun sc u j (show c.index 12=2*0 from rfl)
    (show c.index 13=2*0+1 from rfl) now
  rw [Nat.zero_add] at l r
  have mov:Runs sc u (block [.lit 12 0,.lit 13 1]) b c 2:=straight sc u _ _
  have keep (i) (v₀:i<10 ∨ 21<i) (ne:i≠36):y.index i=x.index i:=by
    rw [p.same _ (by omega)]
    simp only [c,b,after,act,jumped]
    repeat rw [set_ne _ _ (by omega)]
    rcases v₀ with x|x
    · exact f.same i (by omega)
    exact k i x ne
  exact ⟨_,(((run.seq h).seq mov).seq e).mono (by unfold PortScanMeta.fee;omega),
    ⟨fun i q=>keep i (by omega) (by omega),p.field.trans f.field,p.val.trans f.val,p.res.trans f.res⟩,
    fun i m n=>keep _ (.inr m) n,l,r,(p.same 36 (by decide)).trans b₀⟩

#print axioms countPairRun
#print axioms identifyRun
end PortStrips.Recede
