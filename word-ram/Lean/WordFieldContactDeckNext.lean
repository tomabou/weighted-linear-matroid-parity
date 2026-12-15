import WordFieldContactLoadedDeck
import WordFieldContactDeckPocket
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (Loaded Point totalLen extent)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (dimensions)
open WordRelative.Source (Reach contactAt after)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {b f n : Nat}
  {H A₀ : File b} {C : Codec F f} {c : Cursor sc u} {t : TensorBlocks.Table}
  {name : Nat→Nat} {L : Nat→Nat→Int} {R w K : Nat} {S : FiveStore.Store F}

theorem deckNext (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach t sc u (contactAt c).x) (contact : (src c).Contact sc u)
    (loaded : Alumni.Flag.Layout.Loaded t c X) (point : Alumni.Flag.Layout.Point X.index t c) (pre : Pocket t c X H name L R w K)
    (live : Live t u S X) (room : HighAt t u X)
    (plan : Alumni.Plan H.env c)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (history : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (axes : (rack (src c).board).rows.length+(rack (src c).board).cols.length≤physical u.n)
    (area : (region t u (src c)).A≤X.index (header t+1))
    (len : (deckFront t front).length≤n)
    (start : Start (deckFront t front++back) u (jump X front.length) n)
    (space : Small b (n+(13+99*physical u.n)+3+count c*fee (physical u.n)))
    (high : Small b (physical u.n+1)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (deckFront t front++back)
      (state C H (jump X front.length)) (.step (state C B (jump Y (deckFront t front).length))) q ∧
      q≤20+99*physical u.n+count c*fee (physical u.n) ∧
      Start (deckFront t front++back) u (jump Y (deckFront t front).length) (n+q) ∧
      Formed t u (src c) Y ∧ Pocket t c Y B name L R w K ∧ Live t u S Y ∧ HighAt t u Y := by
  rw [←afterDeckEq] at start
  rw [deckFrontLen] at len
  obtain ⟨Y,B,q,run,cost,done,formed,bank,frame,field,_,_⟩:=
    loadedDeck (C:=C) weights front back legal re contact loaded point plan pre.panel.old old history same copy
      axes area live.live.dim len start space high
  obtain ⟨ready,lv,hg⟩:=Pocket.afterDeck legal pre live room bank field area frame
  rw [afterDeckEq,←deckFrontLen] at run done
  exact ⟨Y,B,q,run,cost,done,formed,ready,lv,hg⟩

theorem loadBounds (legal:u.Legal) (next:Reach t sc u (after c)) (high : HighAt t u X) :
    (rack (src c).board).rows.length+(rack (src c).board).cols.length≤physical u.n ∧
      (region t u (src c)).A≤X.index (header t+1) := by
  have lim:=(WordAudit.sizes legal).2.1
  have enough := extent legal next
  obtain ⟨_,_,p⟩:=next
  obtain ⟨_,tr⟩:=p.valid.2.1
  have z:(Low32.Flat.axes (after c)).length≤6*PortController.grand u := (p.valid.1.state.bounded tr).2
  rw [dimensions] at z
  refine ⟨(Nat.le_of_eq (totalLen c)).trans (z.trans (by omega)),?_⟩
  have s := enough
  have aq : (region t u (src c)).A≤(region t u (src c)).S := by
    unfold region
    dsimp
    omega
  exact aq.trans (s.trans high)

#print axioms deckNext
end WordRAM.FieldCPU.ContactSeed.CardWords
