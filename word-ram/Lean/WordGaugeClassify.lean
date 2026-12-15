import WordGaugeBalanced
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

theorem targetDelta (d : Docket w) (mk : j∈w.cs) (on : w.sets j i=true) :
    H w i - goal w j = center w i - Word.target w j := by
  obtain ⟨a,_,_,e⟩:=Word.common d.shape mk
  unfold Word.target center goal
  rw [e _ on,e _ (d.both mk).1]
  grind only

theorem grade (a : Word.Bank sc n w) (d : Docket w) (mk : j∈w.cs) (on : w.sets j i=true) :
    Fine sc n (H w i - goal w j) 12 := by
  rw [targetDelta d mk on]
  obtain ⟨f,p,q⟩:=a.axis _ mk _ on
  obtain ⟨g,s,r⟩:=a.cut _ mk
  have t:=Word.WordOf.minus (show WordOf sc n (center w i) f 4 from ⟨p,q⟩)
    (show WordOf sc n (Word.target w j) g 8 from ⟨s,r⟩)
  exact ⟨_,t⟩

theorem rotate (hj : j<(after c).book.cs.length) :
    goal (after c).book j=goal (baseBook c) (fromCut c j) := by
  let r:=(WordRelative.Source.cycle c).1.restart
  let ax:=Compact.axis (span u) (baseBook c)
  have mk:fromCut c j∈(baseBook c).cs:=(Compact.Indexed.station r.present.base r.present.even).recoverCut
    (by rw [show (after c).book.cs.length=(baseBook c).cs.length from List.length_map _] at hj;exact hj)
  have tipEq : tip (after c).book j=ax.put (tip (baseBook c) (fromCut c j)):=by
    have e:=Compact.tip_eq ax (Compact.cut (baseBook c)) mk
    unfold fromCut at e
    rw [Compact.Alias.encode] at e
    exact e
  unfold goal H
  rw [tipEq]
  let i:=tip (baseBook c) (fromCut c j)
  change (Compact.ledger ax (Compact.cut (baseBook c)) (baseBook c)).p (ax.put i) -
    Spine.depths (Compact.ledger ax (Compact.cut (baseBook c)) (baseBook c)) (ax.put i) -
    (_+_)=_
  rw [aliasDepth,ax.decode]
  change (baseBook c).p (ax.get (ax.put i))-_-
    ((baseBook c).p (ax.get (ax.put i))+(baseBook c).p (ax.get (ax.put i)))=_
  rw [ax.decode]
  rfl

theorem liftAxis (c : Cursor sc u) (i : Nat) :
    H (after c).book i=H (baseBook c) (fromAxis c i) := by
  unfold H
  exact congrArg (fun t=> (baseBook c).p (fromAxis c i)-t)
    (aliasDepth (baseBook c) (Compact.axis (span u) (baseBook c)) (Compact.cut (baseBook c)) _)

theorem Exact.compare (ex : Exact sc h (after c) (grand u) r)
    (hj : j<(after c).book.cs.length) (on : (after c).book.sets j i=true) :
    let w := baseBook c
    let a := fromAxis c i
    let k := fromCut c j
    (w.p (tip w k)+Spine.depths w (tip w k)+(w.p a-Spine.depths w a)=0) ↔
      (H (after c).book i).main=(goal (after c).book j).main ∧
      ∀d<grand u,get h .gram 0 (get h .gram 1 (dir i) 0).toNat d=
        get h .gram 0 (r+steps (after c).book (axes (after c))+2*j+1) d := by
  let rst:=(WordRelative.Source.cycle c).1.restart
  have mk:fromCut c j∈(baseBook c).cs:=(Compact.Indexed.station rst.present.base rst.present.even).recoverCut
    (by rw [show (after c).book.cs.length=(baseBook c).cs.length from List.length_map _] at hj;exact hj)
  have ok:=(WordRelative.Source.cycle c).2.2.2.2.1.state
  have mc:=key_mem hj
  rw [key_dense c hj] at mc
  have mi:=ok.mounted.st.escrow.toNetwork.loc.scope _ mc _ on
  have bank : Word.Bank sc (grand u) (baseBook c):=
    Word.contact rst.contact rst.busy (contactAt c).ok.state.folios.indexed
  have low:=ex.aim j hj
  rw [key_dense c hj] at low
  obtain ⟨p,_,row,bound⟩:=ex.axis i mi
  have fine : Fine sc (grand u) (H (after c).book i-goal (after c).book j) 12 := by
    rw [liftAxis,rotate hj]
    exact grade bank (Docket.vault rst.contact.vault) mk on
  have eq:=visible (ex.row i mi) low (by rw [row,Int.toNat_natCast];exact bound) (ex.cut j hj) fine
  dsimp only
  rw [←eq,liftAxis,rotate hj]
  unfold goal H ParityProgressWitness.height Spine.depths
  grind only

#print axioms Exact.compare
end WordRAM.Native.Low32.Flat.Balanced

