import WordFieldContactDeckNext

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (landed landedLen allowance)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRelative.Source (Reach contactAt after)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f n : Nat} {X : Ctrl F P} {H A₀ : File b} {C : Codec F f}
  {name : Nat→Nat} {L : Nat→Nat→Int} {R w K : Nat} {S : FiveStore.Store F}

/-- Once the signed contact layout and old cuts are retained, the native
continuation creates its own seven-word cards and masks before installing
a resumed search. The code may be appended to any real contact prefix. -/
theorem layoutDeck (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach T sc u (contactAt c).x) (next : Reach T sc u (after c))
    (contact : (src c).Contact sc u)
    (pre : Pocket T c X H name L R w K) (live : Live T u S X) (high : HighAt T u X)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (history : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (pc : (deckFront T (landed T front)).length≤n)
    (fit : Small b (n+2*allowance T u.n+((13+99*physical u.n)+3+count c*fee (physical u.n))))
    (space : Small b (physical u.n+1))
    (start : Start (deckFront T (landed T front)++back) u (jump X front.length) n) :
    let base := deckFront T (landed T front)
    ∃Y B j q,Run C ⟨image b C u,weights⟩ (base++back)
      (state C H (jump X front.length)) (.step (state C B (jump Y base.length))) (j+q) ∧
      j≤2*allowance T u.n ∧ q≤20+99*physical u.n+count c*fee (physical u.n) ∧
      Start (base++back) u (jump Y base.length) (n+j+q) ∧
      Formed T u (src c) Y ∧ Pocket T c Y B name L R w K ∧ Live T u S Y ∧ HighAt T u Y := by
  intro base
  let D:=landed T front
  let sf:=deckSuffix T D++back
  have code : base++back=D++sf := by
    have e : base=D++deckSuffix T D := deckSuffixEq T D
    rw [e,List.append_assoc]
  have len : front.length+253≤n := by
    rw [←landedLen T front]
    exact Nat.le_trans (by
      change D.length≤base.length
      rw [show base=D++deckSuffix T D from deckSuffixEq T D,List.length_append]
      exact Nat.le_add_right _ _) pc
  rw [code] at start
  obtain ⟨Z,A,j,lay,bill,st,now,hi,pocket,main,_,plan,_,loaded,point,_,_,_⟩:=
    Alumni.Flag.Layout.landing (codec:=C) (I:=⟨image b C u,weights⟩)
      (front:=front) (back:=sf) legal re next pre live high start len (fit.down (by omega))
  have old' : ∀i j,get A.main .gram 7 i j=get A₀.main .gram 7 i j := by
    rw [main]
    exact same
  have copy' : ∀i<physical u.n,get A.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1 := by
    rw [main]
    exact copy
  change Run _ _ (D++sf) _ _ _ at lay
  change Start (D++sf) u (jump Z D.length) _ at st
  rw [←code] at lay st
  obtain ⟨l,h⟩:=loadBounds legal next hi
  have word : Small b (n+j+(13+99*physical u.n)+3+count c*fee (physical u.n)) :=
    fit.down (by omega)
  obtain ⟨Y,B,q,run,t,upd,formed,final,live',high'⟩:=
    deckNext (C:=C) weights D back legal re contact loaded point pocket now hi plan old history old' copy'
      l h (Nat.le_trans pc (Nat.le_add_right _ _)) st word space
  exact ⟨Y,B,j,q,lay.append run,bill,t,upd,formed,final,live',high'⟩

#print axioms layoutDeck
end WordRAM.FieldCPU.ContactSeed.CardWords
