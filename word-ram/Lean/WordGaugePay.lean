import WordGaugeAgenda
namespace WordOrbit.Parent
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

open BoardCalendar BoardWalk
variable {N p e : Nat} {g h : Book P} {prev : Nat→Nat} {A : Desk F P}
  {pool : Nat→Roster} {q : Tiles} {xs : Legs} {l : Log F P}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open RebuildMove (bud tip)

theorem walkLength (f a : Nat→Nat) (t n i : Nat) : (walk f a t n i).length≤n:=by
  induction n generalizing i with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [walk,List.length_cons]
    split
    · simp
    exact Nat.succ_le_succ (ih _)

theorem steps {z : RebuildLive.State F (Lex P)} {mk : k∈z.w.keys} {L : List Nat}
    {f a : Nat→Nat} :
    (itinerary (bookTiles L t i f pool a) z k i r mk).length≤L.length := by
  let q:=bookTiles L t i f pool a
  have le:q.units.length≤L.length:= by
    change (boxes L t f pool).length≤_
    rw [boxes,List.length_map];exact List.length_filter_le ..
  have h:q.run.length≤L.length:=Nat.le_trans (walkLength ..) le
  unfold itinerary;dsimp only
  split
  · exact h
  rw [Route.flipped,List.length_map,List.length_reverse];exact h

def branch (N : Nat) (z : RebuildLive.State F (Lex P)) (mk : k∈z.w.keys)
    (l : Log F P) (δ : Lex P) (q : Tiles) (pool cells : Nat→Roster) (r p : Nat) (xs : Legs) : Agenda :=
  let a:=l.before z δ
  let s:=a.spread z k mk δ q p xs.length
  let v:=(a.openArm z k mk δ q pool r p xs).shade cells
  ⟨bud z.w k,p,script s.desk.s.g.block r xs++finish N v r p xs⟩

theorem openPass {z : RebuildLive.State F (Lex P)} {mk : k∈z.w.keys} {δ : Lex P}
    {cells : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
    (bound : bud z.w k<N) :
    let log:=((l.settle z δ).openNow z k mk q pool r p xs).shade cells
    let a:=branch N z mk l δ q pool cells r p xs
    Valid N l.desk.s (Settlement.done log mark cells w kids xs r p t d).front.desk.s a ∧
      a.write.length≤xs.length+1 := by
  dsimp only [branch]
  rw [Log.present]
  constructor
  · intro f m
    have h:=unfoldArm (mk:=mk) (l:=l.before z δ) (δ:=δ) (q:=q) (pool:=pool) (r:=r)
      (p:=p) (xs:=xs) (prev:=f) bound m
    unfold update;rw [List.foldl_append]
    exact paid (dim h)
  rw [List.length_append,length]
  unfold finish;split <;> simp

theorem withPages {δ : Lex P} (h : Station sc u s w)
    {L : List Nat} {routes : Nat→List Nat} {mate : Nat→Nat} {mk : k∈w.cs}
    (bound : bud h.board.w k<N) (same : l.desk=s.desk) (len : L.length≤N) :
    ∃a:Agenda,Valid N s.desk.s (h.withPages l k mk δ L routes mate t d).result.front.desk.s a ∧
       a.write.length≤N+1 := by
  let b:=h.shiftBoard δ
  let D:=bud h.board.w k
  let Y:=s.desk.s.entry D
  let R:=father s.desk D
  let pool:=splitPool u w k routes
  let q:=bookTiles L (tip h.board.w k) Y (splitKey u w k) pool mate
  let p:=(orient b k R Y (q.mate q.t) mk).2
  let xs:=itinerary q b k Y R mk
  let cells:=dictionary s w k q pool
  let names:=remarks l D s.mark q pool (occupied w k (splitKey u w k))
  let bill:=forgetKey (w.tick s.desk s.mark δ) k
  let children:=l.remaining b k mk q xs
  have le:xs.length≤N:=Nat.le_trans steps len
  have pass:=openPass (z:=b) (mk:=mk) (δ:=δ) (l:=l) (q:=q) (pool:=pool) (r:=R)
    (p:=p) (xs:=xs) (cells:=cells) (mark:=names) (kids:=children) (w:=bill) (t:=t) (d:=d) bound
  have valid:=pass.1
  rw [same] at valid
  exact ⟨_,valid,Nat.le_trans pass.2 (Nat.succ_le_succ le)⟩

#print axioms withPages
end WordOrbit.Parent
