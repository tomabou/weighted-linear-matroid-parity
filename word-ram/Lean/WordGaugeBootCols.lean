import WordGaugeBootRows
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

def restore := send 24 20 1 ;;ₜ send 25 21 1 ;;ₜ block restart
theorem load (x : ReadyAt D N j X) (d : Deferred D N a z X)
    (mate : X.ix 20=a) (top : X.ix 21=z) (wa : 2*a<N) (wz : 2*z<N) :
    ∃Y,Runs restore X Y 22 ∧ Wrote D N j (seq [2*a,2*z] 1) X Y ∧
      CursorAt D N (j+2) 0 1 Y := by
  obtain ⟨A,ra,xa,fa,_⟩:=shoot x d.mate (rb:=20) (by omega) (by decide) 1 wa
  obtain ⟨B,rb,xb,fb,sb⟩:=shoot xa.stop ((fa.at 25 (by decide)).trans d.top)
    ((fa.at 21 (by decide)).trans (by omega)) (by decide) 1 wz
  obtain ⟨w,_,c⟩:=back xb.stop ((fb.at 16 (by decide)).trans ((fa.at 16 (by decide)).trans d.zero)) sb
  exact ⟨_,ra.seq (rb.seq (straight B restart)),(xa.next xb).pad w,c⟩

def cols := restore ;;ₜ stream .pair 19 ;;ₜ block bump ;;ₜ stream .pair 17 ;;ₜ
  block [.inc 12] ;;ₜ stream .one 18

theorem colsRun (x : ReadyAt D N j X) (de : Deferred D N a z X) (line : X.ix 19=l)
    (cnt : X.ix 17=c) (mate : X.ix 20=a) (top : X.ix 21=z) (tot : X.ix 18=m)
    (lt : l<c) (le : c≤a) (az : a<z) (zm : z<m) (wide : 2*m≤N) :
    ∃Y,Runs cols X Y (29+19*m) ∧ Wrote D N j (seq (colList c m l a z) 1) X Y := by
  obtain ⟨A,ra,wa,ca⟩:=load x de mate top (by omega) (by omega)
  obtain ⟨B,rb,wb,_,cb⟩:=play (g:=.pair) (o:=0) (l:=0) ca ((wa.of 19 (by decide)).trans line)
    (by decide) (by omega) (by omega) (by decide) (by simp)
  obtain ⟨wc,_,cc⟩:=advance cb
  rw [show 2*l+0+2=2*(l+1)+0 by omega] at cc
  have sc:=wa.next (wb.pad (by rw [length_seq];exact wc))
  obtain ⟨E,re,we,_,ce⟩:=play (g:=.pair) (o:=0) (l:=l+1) cc ((sc.of 17 (by decide)).trans cnt)
    (by decide) lt (by omega) (by decide) (by simp)
  obtain ⟨wg,_,cg⟩:=walk ce (by omega)
  have gw:=we.pad (by rw [length_seq];exact wg)
  have sg:=sc.next (ys:=seq (route (l+1) c 0 .pair) 1) (Z:=StencilCode.after E [.inc 12]) (by
    simp only [List.length_append,length_seq,←Nat.add_assoc]
    exact gw)
  obtain ⟨H,rh,wh,_,_⟩:=play (g:=.one) (o:=1) (l:=c) cg ((sg.of 18 (by decide)).trans tot)
    (by decide) (by omega) wide (by decide) (by simp)
  refine ⟨H,(ra.seq (rb.seq ((straight B bump).seq (re.seq ((straight E [.inc 12]).seq rh))))).mono ?_,?_⟩
  · simp only [bump,List.length_cons,List.length_nil,size];omega
  unfold colList
  rw [seq_append,seq_append,seq_append]
  refine sg.next ?_
  simp only [List.length_append,length_seq,←Nat.add_assoc]
  exact wh

def cmd := rows ;;ₜ cols

theorem both (x : Start D N X) (o : oriented X l t r) (line : X.ix 19=l)
    (cnt : X.ix 17=c) (mate : X.ix 20=a) (top : X.ix 21=z) (tot : X.ix 18=m)
    (lt : l<c) (le : c≤a) (az : a<z) (zm : z<m) (wide : 2*m≤N) :
    ∃Y,Runs cmd X Y (78+41*m) ∧
      Wrote D N 0 (seq (rowList c m l a z t r) 0 ++ seq (colList c m l a z) 1) X Y := by
  obtain ⟨A,ra,wa,da⟩:=rowsRun x o line cnt mate top tot lt le az zm wide
  obtain ⟨B,rb,wb⟩:=colsRun wa.stop da ((wa.of 19 (by decide)).trans line) ((wa.of 17 (by decide)).trans cnt)
    ((wa.of 20 (by decide)).trans mate) ((wa.of 21 (by decide)).trans top)
    ((wa.of 18 (by decide)).trans tot) lt le az zm wide
  exact ⟨B,(ra.seq rb).mono (by omega),wa.next wb⟩
#print axioms both
end WordRAM.Native.Pane.Boot
