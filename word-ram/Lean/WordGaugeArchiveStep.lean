import WordGaugeArchive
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}
variable {xs ys : List Nat}


def more (c : Cursor sc u) (xs : List Nat) :=
  Heritage.write (baseBook c) (selector (contactAt c).x.harvest) (initialLog (rack (contactAt c).x.harvest.board) (contactAt c).x.routes) xs

def prefixOK (c : Cursor sc u) (xs : List Nat) (j : Nat) (ys : List Nat) :=
  (baseBook c).cs.reverse=xs++fromCut c j::ys ∧ j<(baseBook c).cs.length

def finder (c : Cursor sc u) (xs : List Nat) (j : Nat) :=
  selector (contactAt c).x.harvest (more c xs).tray (fromCut c j)

def winner (c : Cursor sc u) (xs : List Nat) (j : Nat) :=
  ((finder c xs j).map (fun r=>dir ((Compact.axis (span u) (baseBook c)).put r))).getD 0

def light (c : Cursor sc u) (xs : List Nat) (i : Nat) :=
  (more c xs).visible (fromAxis c i)

theorem reached (ord : prefixOK c xs j ys) :
    Reached (baseBook c) (selector (contactAt c).x.harvest) (rack (contactAt c).x.harvest.board) (more c xs).tray (fromCut c j::ys) :=
  ⟨xs,ord.1,trayRead _ _ _ _⟩

theorem oldKey (ord : prefixOK c xs j ys) (none_ : finder c xs j=none) :
    fromCut c j∈(contactAt c).x.harvest.board.old := by
  have r:= (WordRelative.Source.cycle c).1.restart
  have m:= (Compact.Indexed.station r.present.base r.present.even).recoverCut ord.2
  change fromCut c j∈((contactAt c).x.harvest.board.old++(contactAt c).x.harvest.board.new).reverse at m
  rcases List.mem_append.mp (List.mem_reverse.mp m) with old|fresh
  · exact old
  obtain ⟨_,choice,_⟩:=touchesContact r.contact r.busy fresh (reached ord)
  have e:=choice.symm.trans none_
  cases e

theorem keyIn (ord : prefixOK c xs j ys) : j∈(after c).book.cs := by
  have u:= (WordOrbit.Packed.renew c).1
  rw [u,List.mem_range]
  rw [show (after c).book.cs.length=(baseBook c).cs.length from List.length_map _]
  exact ord.2

theorem recorded (ord : prefixOK c xs j ys) :
    nextRoutes (contactAt c).x.harvest (contactAt c).x.routes (fromCut c j)=
      listAt (baseBook c) (selector (contactAt c).x.harvest) (more c xs) (fromCut c j) := by
  have r:= (WordRelative.Source.cycle c).1.restart
  have ord₀:=(r.contact.vault.top).order
  rw [show (reserve (contactAt c).x.harvest.board).cs.reverse=xs++fromCut c j::ys from ord.1] at ord₀
  have ne : fromCut c j∉ys:=fun m=>
    (List.pairwise_cons.mp (List.pairwise_append.mp ord₀).2.1).1 _ m (fun _ y=>y)
  unfold nextRoutes archive
  rw [show (reserve (contactAt c).x.harvest.board).cs.reverse=xs++fromCut c j::ys from ord.1,appended]
  exact (retained _ _ (Heritage.record (baseBook c) (selector (contactAt c).x.harvest) (more c xs) (fromCut c j)) ne).trans (ite_eq_left rfl)

theorem flipVisible (ord : prefixOK c xs j ys) (i : Nat) :
    light c (xs++[fromCut c j]) i =
      if (after c).book.sets j i then decide (i∈(after c).routes j) else light c xs i := by
  have eq : (after c).book.sets j i=(baseBook c).sets (fromCut c j) (fromAxis c i):=rfl
  rw [eq,light,more,appended]
  split
  next on=>
    change (if (baseBook c).sets (fromCut c j) (fromAxis c i) then
      Heritage.marker (listAt (baseBook c) (selector (contactAt c).x.harvest) (more c xs) (fromCut c j)) (fromAxis c i)
      else _) = _
    rw [ite_eq_left on]
    exact Bool.eq_iff_iff.mpr (by rw [Heritage.marked,decide_eq_true_eq,aliasAt,recorded ord])
  next no=>
    change (if (baseBook c).sets (fromCut c j) (fromAxis c i) then _ else light c xs i)=_
    rw [ite_eq_right no]

theorem rowExposure (ord : prefixOK c xs j ys) (i : Nat) :
    i∈(after c).routes j→(after c).book.sets j i=true :=
  ((Compact.ready (WordRelative.Source.cycle c).1.restart).folios.stored _ (keyIn ord)).1.inner _

theorem picked (ord : prefixOK c xs j ys) (on : (after c).book.sets j i=true)
    (choice : finder c xs j=some r) :
    i∈(after c).routes j ↔ i≠tip (after c).book j ∧ dir i≠winner c xs j ∧ light c xs i=true := by
  have a:=(WordRelative.Source.cycle c).1.restart
  let k:=fromCut c j
  let ax:=Compact.axis (span u) (baseBook c)
  have mk:k∈(baseBook c).cs:=(Compact.Indexed.station a.present.base a.present.even).recoverCut ord.2
  have live:fromAxis c i∈(more c xs).tray.axes:=by
    have x:=tour a.contact.vault (selector (contactAt c).x.harvest) xs
    rw [more,trayRead]
    dsimp only [baseBook,initialLog]
    rw [x.toLayout.axes]
    exact (maskLive (contactAt c).x.harvest.board (k:=fromCut c j) (i:=fromAxis c i) on).1
  have tipEq : tip (after c).book j=ax.put (tip (baseBook c) k):=by
    have e:=Compact.tip_eq ax (Compact.cut (baseBook c)) mk
    unfold k fromCut at e
    rw [Compact.Alias.encode] at e
    exact e
  have eq (t : Nat) : i=ax.put t ↔ fromAxis c i=t:=by
    exact ⟨fun e=>by rw [e];exact ax.decode _,fun e=>e ▸ (ax.encode _).symm⟩
  change selector _ _ _=some r at choice
  rw [aliasAt,recorded ord,listAt,choice]
  unfold winner
  rw [show finder c xs j=some r from choice]
  change _ ↔ _ ∧ dir i≠dir (ax.put r) ∧ _
  simp only [List.mem_filter,live,port,Bool.and_eq_true,decide_eq_true_eq,tipEq,dir,
    Nat.add_right_cancel_iff,ne_eq,eq,light,show (baseBook c).sets (fromCut c j) (fromAxis c i)=true from on]
  unfold k
  grind

#print axioms picked
#print axioms flipVisible
end Archive

end Tint
end WordRAM.Native.Low32.Chrono
