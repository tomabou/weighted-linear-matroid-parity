import WordGaugeBootFirst
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

def delay (r : Nat) := block [.mov r 12] ;;ₜ block bump
theorem stall (x : CursorAt D N j (2*l) 0 X) (reg : r=24 ∨ r=25) :
    ∃Y,Runs (delay r) X Y 4 ∧ Wrote D N j [] X Y ∧
      (∀q,16≤q→q≤26→q≠r→Y.ix q=X.ix q) ∧
      Y.ix r=Pane.key D N (2*l) ∧ CursorAt D N j (2*(l+1)) 0 Y := by
  let z:=StencilCode.after X [.mov r 12]
  have kept (q : Nat) (ne : q≠r) : z.ix q=X.ix q:=by
    simp [z,StencilCode.after,act,setI,ParityMachine.put,ne]
  have w : Wrote D N j [] X z:=stay x.toReadyAt rfl (fun q h=>kept _ (by omega))
  have c : CursorAt D N j (2*l) 0 z:=
    ⟨w.stop,(kept _ (by omega)).trans x.key,(kept _ (by omega)).trans x.block,
      (kept _ (by omega)).trans x.side⟩
  obtain ⟨wb,fb,cb⟩:=advance c
  rw [show 2*l+2=2*(l+1) by omega] at cb
  refine ⟨_,(straight X [.mov r 12]).seq (straight z bump),w.pad wb,
    fun q l h ne=>(fb q l h).trans (kept q ne),(fb r (by omega) (by omega)).trans ?_,cb⟩
  simp [z,StencilCode.after,act,setI,ParityMachine.put,x.key]

def rows := first ;;ₜ stream .one 20 ;;ₜ delay 24 ;;ₜ stream .one 21 ;;ₜ delay 25 ;;ₜ stream .one 18

structure Deferred (D N a z : Nat) (X : Tape F) : Prop where
  zero : X.ix 16=Pane.key D N 0
  mate : X.ix 24=Pane.key D N (2*a)
  top : X.ix 25=Pane.key D N (2*z)

theorem rowsRun (x : Start D N X) (o : oriented X l t r) (line : X.ix 19=l)
    (cnt : X.ix 17=c) (mate : X.ix 20=a) (top : X.ix 21=z) (tot : X.ix 18=m)
    (lt : l<c) (le : c≤a) (az : a<z) (zm : z<m) (wide : 2*m≤N) :
    ∃Y,Runs rows X Y (49+22*m) ∧ Wrote D N 0 (seq (rowList c m l a z t r) 0) X Y ∧ Deferred D N a z Y := by
  obtain ⟨A,ra,wa,zero,ca⟩:=firstRun x o line cnt lt (by omega)
  obtain ⟨B,rb,wb,fb,cb⟩:=play (g:=.one) (o:=0) (l:=c) ca ((wa.of 20 (by decide)).trans mate)
    (by decide) le (by omega) (by decide) (by simp)
  obtain ⟨C,rc,wc,fc,kc,cc⟩:=stall (r:=24) (l:=a) cb (by decide)
  have sc:=wa.next (wb.pad (by rw [length_seq];exact wc))
  obtain ⟨E,re,we,fe,ce⟩:=play (g:=.one) (o:=0) (l:=a+1) cc ((sc.of 21 (by decide)).trans top)
    (by decide) az (by omega) (by decide) (by simp)
  obtain ⟨G,rg,wg,fg,kg,cg⟩:=stall (r:=25) (l:=z) ce (by decide)
  have gw:=we.pad (by rw [length_seq];exact wg)
  have sg:=sc.next (ys:=seq (route (a+1) z 0 .one) 0) (Z:=G) (by
    simp only [List.length_append,length_seq,←Nat.add_assoc]
    exact gw)
  obtain ⟨H,rh,wh,fh,_⟩:=play (g:=.one) (o:=0) (l:=z+1) cg ((sg.of 18 (by decide)).trans tot)
    (by decide) zm wide (by decide) (by simp)
  refine ⟨H,(ra.seq (rb.seq (rc.seq (re.seq (rg.seq rh))))).mono ?_,?_,?_,?_,?_⟩
  · simp only [size];omega
  · unfold rowList
    rw [seq_append,seq_append,seq_append]
    refine sg.next ?_
    simp only [List.length_append,length_seq,←Nat.add_assoc]
    exact wh
  · rw [fh.at 16 (by decide),fg 16 (by decide) (by decide) (by decide),fe.at 16 (by decide),
      fc 16 (by decide) (by decide) (by decide),fb.at 16 (by decide),zero]
  · rw [fh.at 24 (by decide),fg 24 (by decide) (by decide) (by decide),fe.at 24 (by decide),kc]
  · rw [fh.at 25 (by decide),kg]
#print axioms rowsRun
end WordRAM.Native.Pane.Boot
