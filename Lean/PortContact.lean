import PortFlags
import ParityGrowthRun
import ParityPricePlain

/-! Characterization and uniqueness of the first sending row and receiving pair; a gate need not be unique. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y : Ctrl F P} {i j k r s a b : Nat}

def Contact (u : Input F P) (x : Ctrl F P) (r s : Nat) :=
  (table u x).M r s ≠ 0 ∧ (shifted u x).h r + (shifted u x).h s = 0

theorem baseAt (h : Ready sc u x) (even : u.m%2=0) (nz : (table u x).M r s ≠ 0) :
    i = (r-(u.n+u.m))/2 → j = s/2 →
    r = root u i ∧ cell u x i j ∧ stored x s - stored x r = gap u x i j := by
  obtain ⟨rr,_,_,ls⟩ := shape h.beginState even (i:=r) (j:=s) nz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rr
  intro e f
  have : i=v := by unfold root at e;omega
  subst v j
  have hi := List.mem_range.mp hv
  have size := bounds even
  have hj : s/2 < count u := by omega
  refine ⟨rfl,⟨hi,hj,?_⟩,?_⟩
  · have eq := tableAt h.beginState even hi hj (s%2) (by omega)
    change (table u x).M _ _ = x.field _ at eq
    rw [show 2*(s/2)+s%2=s by omega] at eq
    rw [eq] at nz
    unfold hit
    by_cases e : s=2*(s/2)
    · left; rwa [←e]
    · right; rwa [show 2*(s/2)+1=s by omega]
  · change pairPrice x (s/2) - pairPrice x (root u i/2) = _
    rw [launchIndex u even,show 2*(count u+i)/2=count u+i by omega]
    rfl

theorem bestExists (h : Ready sc u x) (even : u.m%2=0) :
    ∃ i j, AtBest u x i j ∧ hit u x i j := by
  obtain ⟨r,s,nz,e⟩ := h.event.first.2.1
  obtain ⟨_,c,m⟩ := baseAt h even nz rfl rfl
  exact ⟨_,_,⟨c.1,c.2.1,e.trans m⟩,c.2.2⟩

theorem contactIff (h : Ready sc u x) (even : u.m%2=0) (nz : (table u x).M r s ≠ 0) :
    Contact u x r s ↔ best x = stored x s - stored x r := by
  obtain ⟨_,p,q,e⟩ := point h.beginState even (i:=r) (j:=s) nz
  change (before u x).role r = _ at p
  change (before u x).role s = _ at q
  change (before u x).h r + (before u x).h s = stored x s - stored x r at e
  rw [Contact,←e]
  simp only [shifted,ParityGuard.advance,p,q,ParityGuard.move]
  grind

theorem onPair (h : Ready sc u x) (even : u.m%2=0) (w : AtBest u x i j)
    (hb : b ≤ 1) : Contact u x (root u i) (2*j+b) ↔ Firing u x i j b := by
  have f := tableAt h.beginState even w.1 w.2.1 b hb
  change (table u x).M _ _ = x.field _ at f
  have n : (table u x).M (root u i) (2*j+b) ≠ 0 ↔ Firing u x i j b := by rw [f]; rfl
  refine ⟨fun c => n.mp c.1,fun c => (contactIff h even (n.mpr c)).mpr ?_⟩
  change _ = pairPrice x ((2*j+b)/2) - pairPrice x (root u i/2)
  rw [show (2*j+b)/2=j by omega,launchIndex u even,show 2*(count u+i)/2=count u+i by omega]
  exact w.2.2

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem contactUnique (h : Ready sc u x) (even : u.m%2=0) (w : AtBest u x i j)
    (c : Contact u x r s) : r = root u i ∧ s/2=j := by
  obtain ⟨e,k,g⟩ := baseAt h even c.1 rfl rfl
  have p : Written sc u x (grand u) := h.beginState.prices
  have v := (contactIff h even c.1).mp c
  obtain ⟨l,m⟩ := locateUnique p w (a:=(r-(u.n+u.m))/2) (b:=s/2) ⟨k.1,k.2.1,v.trans g⟩
  exact ⟨by rw [l];exact e,m.symm⟩

#print axioms bestExists
#print axioms onPair
#print axioms contactUnique
end PortEvent
