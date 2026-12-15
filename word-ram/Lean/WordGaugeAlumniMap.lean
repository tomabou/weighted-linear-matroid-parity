import WordGaugeAlumni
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
def src (c:Cursor sc u):=(contactAt c).x.harvest
def side (_c:Cursor sc u) (j:Nat) (r:Bool):=span u+2*j+r.toNat
def baseRow (c:Cursor sc u) (j:Nat):=hint (src c) (fromCut c j)
def shift (c:Cursor sc u) (j:Nat) (r:Bool):=if r then 1-sw (src c) j else sw (src c) j
def prior (c:Cursor sc u) (i:Nat):=previous (src c) u i

set_option linter.unusedSimpArgs false in
theorem combine (hj:j<totalC c) (r:Bool):
    dir (fromAxis c (side c j r))=
      if baseRow c j=0 then dir (prior c (side c j r)) else baseRow c j+shift c j r := by
  let U:=src c
  let k:=fromCut c j
  have a:U.Restart sc u (contactAt c).x.routes:=(WordRelative.Source.cycle c).1.restart
  have idx:=Compact.Indexed.station a.present.base a.present.even
  have mk:=idx.recoverCut hj
  have ⟨l,v⟩:=idx.links mk
  rw [(Compact.cut (reserve U.board)).encode] at l v
  have raw:(fromAxis c (span u+2*j),fromAxis c (span u+2*j+1))=twin U.board k:=by
    unfold fromAxis baseBook
    change ((Compact.axis (span u) (reserve U.board)).get _,
      (Compact.axis (span u) (reserve U.board)).get _)=_
    rw [←v,←l,(Compact.axis (span u) (reserve U.board)).decode,(Compact.axis (span u) (reserve U.board)).decode]
    rfl
  have m:k∈U.ledger.cs:=back a hj
  have t:=a.contact.phase.base.escrow.toNetwork
  have ga:=t.gateway U.walk m
  have gh:(U.board.gate k).row=(U.ledger.names U.front.desk.vacant U.walk k).1:=ga.1
  have gv:(U.board.gate k).col=(U.ledger.names U.front.desk.vacant U.walk k).2:=ga.2.1
  have ne : (U.board.gate k).row≠(U.board.gate k).col := by
    intro eq
    have pr:=t.proxy U.walk m
    have l : U.ledger.copied U.front.desk.vacant (U.board.gate k).row=(U.ledger.link k).1 :=
      (congrArg _ ga.1).trans pr.1
    have v : U.ledger.copied U.front.desk.vacant (U.board.gate k).col=(U.ledger.link k).2 :=
      (congrArg _ ga.2.1).trans pr.2
    rw [eq,v] at l
    exact ((t.own _ m _ m).mpr rfl) (congrArg _ l.symm)
  have lhs:fromAxis c (span u+2*j)=(U.board.active k).row:=congrArg Prod.fst raw
  have rhs:fromAxis c (span u+2*j+1)=(U.board.active k).col:=congrArg Prod.snd raw
  have known:(prior c (span u+2*j),prior c (span u+2*j+1))=
      if WordOrbit.Packed.flip U k then ((U.ledger.link k).2,(U.ledger.link k).1) else U.ledger.link k:=
    WordOrbit.Packed.couple a hj
  have se : sw (src c) j=(WordOrbit.Packed.flip U k).toNat:=rfl
  have be:baseRow c j=hint U k:=rfl
  rw [be,hint,shift,se]
  rcases WordOrbit.Packed.turn U.board k with ⟨x,y⟩|⟨x,y⟩
  all_goals
    simp only [x,gh,gv] at lhs
    simp only [y,gh,gv] at rhs
    simp only [WordOrbit.Packed.flip,x,decide_eq_true_eq,ne,ite_false,ite_true,Prod.ext_iff] at known
    by_cases on:hits U k=true
    · have p:=(Salary.Roster.paid a m).mp on
      cases r <;> simp [side,dir,lhs,rhs,WordOrbit.Packed.flip,x,ne,on,Books.names,p,Books.freshPair]
    have p:=(mt (Salary.Roster.paid a m).mpr on)
    cases r <;> simp [side,dir,lhs,rhs,WordOrbit.Packed.flip,x,ne,on,Books.names,p,known.1,known.2]

theorem low (mi:i<span u):fromAxis c i=i:=
  (Compact.Indexed.station (WordRelative.Source.cycle c).1.restart.present.base
    (WordRelative.Source.cycle c).1.restart.present.even).fixedBack mi

theorem high (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (mi:i<totalT c) :
    fromAxis c i<physical u.n:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have pv:prior c i<physical u.n:=(WordOrbit.Packed.high legal re).2 _ (WordOrbit.Packed.priorAxis r mi)
  by_cases l:i<span u
  · unfold prior src at pv;rw [WordOrbit.Packed.onReal r l] at pv
    rw [low l];exact pv
  let j:=(i-span u)/2
  have mj:j<totalC c:=by unfold j;unfold WordRAM.Native.Low32.Chrono.Tint.Archive.size at mi;unfold WordRAM.Native.Low32.Chrono.Tint.Archive.count;omega
  obtain ⟨e,he⟩:∃e:Bool,i=side c j e:=by
    by_cases h:i=span u+2*j
    · exact ⟨false,h⟩
    exact ⟨true,by change i=span u+2*j+1;unfold j at *;omega⟩
  have hb:=WordOrbit.Stamp.vacancy legal re (show fromCut c j∈(contactAt c).x.book.cs from back r mj)
  have sw':shift c j e≤1:=by
    unfold shift sw
    cases e <;>cases WordOrbit.Packed.flip (src c) (WordOrbit.Packed.old (src c) j) <;>decide
  have z:=combine mj e
  rw [he] at pv ⊢
  have row : baseRow c j≤2*(contactAt c).x.line.desk.vacant+2*fromCut c j+1:=by
    unfold baseRow hint
    split
    · exact Nat.le_refl _
    exact Nat.zero_le _
  unfold dir at z
  change fromAxis c (side c j e)+1≤physical u.n
  rw [z];split <;> omega

structure Found (h:Mem b) (c:Cursor sc u) : Prop where
  anchors:∀j<totalC c,get h .gram 15 (fromCut c j) 0=baseRow c j
  key:∀j<totalC c,get h .gram 5 (j+1) 5=fromCut c j
  turn:∀j<totalC c,get h .gram 5 (j+1) 7=sw (src c) j
  copy:∀i<totalT c,get h .gram 5 (i+1) 0=dir (prior c i)
  roster:∀j<(Flat.axes (after c)).length,
    get h .gram 5 (j+1) 6=dir (atAxis (Flat.axes (after c)) j)

theorem found (z:WordRAM.FieldCPU.Gift.Charged c H B L₀ R₀ w₀ K) (m:Hints H.main (src c)):
    Found B.main c:=
  ⟨fun _ hj=>(z.history 15 (.inr rfl) _ 0).trans (m _ (back (WordRelative.Source.cycle c).1.restart hj)),
    z.labels,z.turns,z.prev,z.roster⟩

#print axioms high
#print axioms found
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
