import PortTwinHarvest
import PortRosterPacket
/-! Reuse the existing seven-word copy card stream. Only the two
target slots and physical orientation flag are needed here. Column
p.col becomes the extra *row*; the rule reverses for p.row. -/
namespace PortCopyRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortTwin (Card cards)
open PortRoster (Roster Shows Encoded Layout bounds regions)
open PortRoster.Roles (Wide Notice Args Growth)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open TensorBlocks (Table)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {r : Roster} {R C : List Nat}

def notice (p : Gate Nat) : Notice := ⟨true,p.col,p.row⟩
def triple (p : Gate Nat) : Notice := ⟨!p.tipRow,PortTwin.tip p,PortTwin.bud p⟩

structure Header (N : Nat) (x : Ctrl F P) (J : Nat) (p : Gate Nat) : Prop where
  tip : x.index J=PortTwin.tip p
  bud : x.index (J+1)=PortTwin.bud p
  mode : x.index (J+2)=(!p.tipRow).toNat
  row : p.col<N
  col : p.row<N

def stream (N : Nat) (x : Ctrl F P) : Nat → List (Gate Nat) → Prop
  | _,[] => True
  | J,p::ps => Header N x J p ∧ stream N x (J+7) ps

theorem project (b : cards N M A x a m J ps) : stream N x J ps := by
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨⟨b.1.tip,b.1.bud,b.1.mode,b.1.toRow,b.1.toCol⟩,ih b.2⟩

theorem stream.keep (b : stream (physical u.n) x J ps)
    (w : Wide t u x y) (lo : extent t u + physical u.n≤J) :
    stream (physical u.n) y J ps := by
  have := bounds t u
  unfold physical at lo
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨⟨?_,?_,?_,b.1.row,b.1.col⟩,ih b.2 (by omega)⟩
    · exact (w.keep _ (by omega) (.inr lo)).trans b.1.tip
    · exact (w.keep _ (by omega) (by omega)).trans b.1.bud
    exact (w.keep _ (by omega) (by omega)).trans b.1.mode

theorem scratch (v : Encoded t u r x) (g : Untouched x y 10 25) : Encoded t u r y := by
  have := bounds t u
  intro i m
  exact (g.same _ (by omega)).trans (v i m)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def swap : List Atom := [.mov 11 22,.mov 22 23,.mov 23 11,.lit 24 1]
def skipFour : List Atom := [.inc 25,.inc 25,.inc 25,.inc 25,.lit 11 0]
def orient := block skipFour ;;ₚ fork (.le 24 11) (block swap) skip
def decode := PortRoster.Roles.unpack ;;ₚ orient

theorem orientRun (sc : Scalars P) (u : Input F P) (h : Args x (triple p))
    (pos : x.index 25=J+3) :
    ∃ y, Runs sc u orient x y 11 ∧ Untouched x y 10 25 ∧ Args y (notice p) ∧
      y.index 25=J+7 := by
  let v:=after sc x skipFour
  have a : Runs sc u (block skipFour) x v 5:=straight sc u x _
  have clean : Untouched x v 10 25 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i l
    simp only [v,skipFour,after,act];repeat rw [set_ne _ _ (by omega)]
  have endAt : v.index 25=J+7 := by simp [v,skipFour,after,act,setI,put,pos]
  have eq : v.index 24=(!p.tipRow).toNat := h.tag
  have pair : v.index 22=PortTwin.tip p ∧ v.index 23=PortTwin.bud p := ⟨h.row,h.col⟩
  have z : v.index 11=0:=rfl
  cases c : p.tipRow with
  | false =>
    have b : ¬test v (.le 24 11) := by rw [test,eq,z,c];decide
    refine ⟨v,(a.seq (Runs.no b (Runs.skip sc u v) _)).mono (by omega),clean,
      ⟨?_,?_,?_⟩,endAt⟩
    · simpa [notice,PortTwin.tip,c] using pair.1
    · simpa [notice,PortTwin.bud,c] using pair.2
    · simpa [notice,c] using eq
  | true =>
    have b : test v (.le 24 11) := by rw [test,eq,z,c];decide
    let y:=after sc v swap
    have r : Runs sc u (block swap) v y 4 := straight sc u v _
    refine ⟨y,(a.seq (Runs.yes b r _)).mono (by omega),⟨?_,clean.field,clean.val,clean.res⟩,
      ⟨?_,?_,rfl⟩,endAt⟩
    · intro i l
      simp only [y,swap,after,act]
      repeat rw [set_ne _ _ (by omega)]
      exact clean.same i l
    · change v.index 23=p.col
      simpa [PortTwin.bud,c] using pair.2
    · change v.index 22=p.row
      simpa [PortTwin.tip,c] using pair.1

theorem decodeRun (sc : Scalars P) (u : Input F P) (h : Header N x J p)
    (pc : x.index 25=J) (lo : 49<J) :
    ∃ y,Runs sc u decode x y 17 ∧ Untouched x y 10 25 ∧ Args y (notice p) ∧
      y.index 25=J+7 := by
  have a : PeelArray.Block x.index J (PortRoster.Roles.words [triple p]) :=
    ⟨h.tip,h.bud,h.mode,trivial⟩
  obtain ⟨y,s,c,q,i⟩ := PortRoster.Roles.unpackRun sc u pc lo a
  obtain ⟨z,r,d,o,e⟩ := orientRun sc u q i
  exact ⟨z,s.seq r,⟨fun k v=>(d.same k v).trans (c.same k v),d.field.trans c.field,
    d.val.trans c.val,d.res.trans c.res⟩,o,e⟩

#print axioms decodeRun
end PortCopyRoster
