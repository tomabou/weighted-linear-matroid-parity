import PortPackMesh
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

/-- The first three legacy fields and the parked logical name and bud
do not move during compaction. The last three fields carry the new
key, tip, and bud. The q address stays put. -/
structure Seal (x : Ctrl F P) (N J D R : Nat) (w : Books P) (a b : Alias) (k : Nat) : Prop where
  name : x.index D=k
  raw : x.index J=tip w k
  old : x.index (D+1)=bud w k
  side : x.index (J+2)=(rotate w k).toNat
  ptr : x.index (J+3)=R
  key : x.index (J+4)=b.put k
  top : x.index (J+5)=tip (ledger a b w) (b.put k)
  donor : x.index (J+6)=bud (ledger a b w) (b.put k)
  fee : Deck.value x J=(ledger a b w).q (b.put k)
  bits : ∀i,i<N→x.index (R+i)=((ledger a b w).sets (b.put k) i).toNat

def Stamped (x : Ctrl F P) (N : Nat) (w : Books P) (a b : Alias) : Nat→Nat→Nat→List Nat→Prop
  | _,_,_,[]=>True
  | J,D,R,k::ks=>Seal x N J D R w a b k ∧ Stamped x N w a b (J+7) (D+2) (R+N) ks

theorem Stamped.atIndex (h : Stamped x N w a b J D R ks) (hi : i<ks.length) :
    Seal x N (J+7*i) (D+2*i) (R+N*i) w a b ks[i] := by
  induction ks generalizing J D R i with
  | nil=>simp at hi
  | cons k ks ih=>
    cases i with
    | zero=>simpa using h.1
    | succ i=>
      have z:=ih h.2 (i:=i) (by simpa using hi)
      rw [List.getElem_cons_succ,Nat.mul_succ N,show J+7*(i+1)=J+7+7*i by omega,
        show D+2*(i+1)=D+2+2*i by omega,show R+(N*i+N)=R+N+N*i by omega]
      exact z

theorem Seal.move (h : Seal x N J D R w a b k)
    (card : ∀i,J≤i→i<J+7→y.index i=x.index i)
    (keys : ∀i,D≤i→i<D+2→y.index i=x.index i)
    (data : ∀i,R≤i→i<R+N→y.index i=x.index i)
    (paid : Deck.value y J=Deck.value x J) : Seal y N J D R w a b k :=
  ⟨(keys _ (by omega) (by omega)).trans h.name,(card _ (by omega) (by omega)).trans h.raw,
   (keys _ (by omega) (by omega)).trans h.old,(card _ (by omega) (by omega)).trans h.side,
   (card _ (by omega) (by omega)).trans h.ptr,(card _ (by omega) (by omega)).trans h.key,
   (card _ (by omega) (by omega)).trans h.top,(card _ (by omega) (by omega)).trans h.donor,
   paid.trans h.fee,fun _ hi=>(data _ (by omega) (by omega)).trans (h.bits _ hi)⟩

theorem Stamped.move (h : Stamped x N w a b J D R ks)
    (card : ∀i,J≤i→i<J+7*ks.length→y.index i=x.index i)
    (keys : ∀i,D≤i→i<D+2*ks.length→y.index i=x.index i)
    (data : ∀i,R≤i→i<R+N*ks.length→y.index i=x.index i)
    (paid : ∀i,J≤i→i+2≤J+7*ks.length→Deck.value y i=Deck.value x i) :
    Stamped y N w a b J D R ks := by
  induction ks generalizing J D R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons,Nat.mul_succ] at data
    rw [List.length_cons] at card keys paid
    exact ⟨h.1.move (fun _ m l=>card _ m (by omega)) (fun _ m l=>keys _ m (by omega))
      (fun _ m l=>data _ m (by omega)) (paid _ (by omega) (by omega)),
      ih h.2 (fun _ m l=>card _ (by omega) (by omega)) (fun _ m l=>keys _ (by omega) (by omega))
        (fun _ m l=>data _ (by omega) (by omega)) (fun _ m l=>paid _ (by omega) (by omega))⟩

theorem Seal.link (s : Seal x N J D R w a b k) (mk : k∈w.cs) :
    (if x.index (J+2)=0 then (x.index (J+5),x.index (J+6))
     else (x.index (J+6),x.index (J+5)))=(ledger a b w).link (b.put k) := by
  rw [s.side,s.top,s.donor,tip_eq a b mk,bud_eq a b mk,PortChart.Exit.Compact.gate a b mk]
  cases e : w.sets k (w.link k).1 <;>
    simp [rotate,PortChart.Exit.Reopen.Gauge.row,tip,bud,e]

#print axioms Seal.link
#print axioms Stamped.atIndex
#print axioms Stamped.move
end PortGauge.Trim.Pack
