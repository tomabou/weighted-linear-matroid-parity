import WordGaugeProjectDeck
import WordFieldDonorLabels
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawCells Labels)
open WordRAM.FieldCPU.DonorScan.Deck (Filled read)
open WordRAM.FieldCPU.DonorScan.Deck
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

def compact (c:Cursor sc u) := (Compact.axis (span u) (baseBook c)).put

theorem order (p:Reached (baseBook c) (selector (src c)) (rack (src c).board) g₁ ks):
    (Flat.axes (after c)).map (fromAxis c)=g₁.rows++g₁.cols:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have idx:=Compact.Indexed.station r.present.base r.present.even
  let alias₀:=Compact.axis (span u) (baseBook c)
  obtain ⟨bf,_,rfl⟩:=p
  change ((Compact.chart alias₀ (post (src c) (contactAt c).x.routes)).axes.map alias₀.get)=
    (traverse (baseBook c) (selector (src c)) (rack (src c).board) bf).axes
  have kp:Compact.Keeps alias₀ (post (src c) (contactAt c).x.routes):=idx.preserves
  rw [kp.axes,List.map_map]
  simp [Function.comp_def,Compact.Alias.decode]
  exact r.tour.toLayout.axes.trans (tour r.contact.vault (selector (src c)) bf).toLayout.axes.symm

def OnTape (X:Ctrl F P) (c:Cursor sc u) (p:Nat):=
  ∀j<totalT c,
    X.index (p+4*j)=logical c j ∧ X.index (p+4*j+1)=X.index 27+logical c j ∧
    X.index (p+4*j+2)=dense c j ∧ X.index (p+4*j+3)=0

theorem ofFilled (v:Filled σ d p 0 (totalT c) (logical c) (dense c))
    (base:X.index 27=d) (same:∀i,p≤i→i<p+4*totalT c→X.index i=read σ i): OnTape X c p:=by
  intro j mj
  have t:=v j mj
  rw [Nat.zero_add] at t
  rw [base]
  exact ⟨(same _ (by omega) (by omega)).trans (t 0 (by change 0<4;decide)),
    (same _ (by omega) (by omega)).trans (t 1 (by change 1<4;decide)),
    (same _ (by omega) (by omega)).trans (t 2 (by change 2<4;decide)),
    (same _ (by omega) (by omega)).trans (t 3 (by change 3<4;decide))⟩

theorem itemAt (t:OnTape X c p) (q: (Flat.axes (after c)).map (fromAxis c)=xs++ks)
    (m:j<ks.length):
    X.index (p+4*(xs.length+j))=atAxis ks j ∧
    X.index (p+4*(xs.length+j)+1)=X.index 27+atAxis ks j ∧
    X.index (p+4*(xs.length+j)+2)=compact c (atAxis ks j) ∧
    X.index (p+4*(xs.length+j)+3)=0:=by
  have len:=congrArg List.length q
  rw [List.length_map,List.length_append,dimensions] at len
  have l:xs.length+j<totalT c:=by omega
  have eq:logical c (xs.length+j)=atAxis ks j:=by
    have e:=congrArg (fun ys=>ys[xs.length+j]?) q
    simp only [List.getElem?_map,List.getElem?_append_right (by omega:xs.length≤xs.length+j),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem m] at e
    have lim:xs.length+j<(Flat.axes (after c)).length:=by rw [dimensions];exact l
    rw [List.getElem?_eq_getElem lim,Option.map_some,Option.some.injEq] at e
    simpa [logical,dense,atAxis,List.getElem?_eq_getElem m,List.getElem?_eq_getElem lim] using e
  rw [←eq]
  have h:compact c (logical c (xs.length+j))=dense c (xs.length+j):=Compact.Alias.encode _ _
  rw [h]
  exact t _ l

theorem chainAt (t:OnTape X c p) (q: (Flat.axes (after c)).map (fromAxis c)=xs++ks):
    RawCells X (p+4*xs.length) ks ∧
    Labels X (compact c) (fun _=>0) (p+4*xs.length) ks:=by
  induction ks generalizing xs with
  | nil=>exact ⟨trivial,trivial⟩
  | cons i is ih=>
    have z:=itemAt t q (j:=0) (by simp)
    change X.index (p+4*xs.length)=i ∧ _ at z
    have u:=ih (xs:=xs++[i]) (by rw [q,List.append_assoc,List.singleton_append])
    rw [List.length_append,List.length_singleton,show p+4*(xs.length+1)=p+4*xs.length+4 by omega] at u
    exact ⟨⟨z.1,z.2.1,u.1⟩,⟨z.2.2.1,z.2.2.2,u.2⟩⟩

def cursor (p:Nat) (g₁:Tray F) (w:Books P) (k:Nat):=
  if Reopen.Gauge.row w k then p+4*g₁.rows.length else p
theorem decks (t:OnTape X c p)
    (v:Reached (baseBook c) (selector (src c)) (rack (src c).board) g₁ ks)
    (k:Nat):
    let w:=baseBook c
    let pos:=cursor p g₁ w k
    RawCells X pos (opposite g₁ w k) ∧
    Labels X (compact c) (fun _=>0) pos (opposite g₁ w k):=by
  intro w pos
  unfold pos cursor opposite
  have h:=order v
  split
  · exact chainAt t h
  have aux : ∀(ys zs:List Nat),(Flat.axes (after c)).map (fromAxis c)=ys++zs→
      RawCells X p ys ∧ Labels X (compact c) (fun _=>0) p ys:=by
    intro ys zs eq
    have all:=chainAt (xs:=[]) (ks:=ys++zs) t eq
    clear eq
    change RawCells X p _ ∧ Labels X _ _ p _ at all
    suffices ∀r,RawCells X r (ys++zs) ∧ Labels X (compact c) (fun _=>0) r (ys++zs) →
        RawCells X r ys ∧ Labels X (compact c) (fun _=>0) r ys from this _ all
    clear all
    induction ys with
    | nil=>exact fun _ _=>⟨trivial,trivial⟩
    | cons l ls ih=>
      intro r i
      have u:=ih (r+4) ⟨i.1.2.2,i.2.2.2⟩
      exact ⟨⟨i.1.1,i.1.2.1,u.1⟩,⟨i.2.1,i.2.2.1,u.2⟩⟩
  exact aux _ _ h

#print axioms decks
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
