import WordGiftWatermark
import WordGaugeMarkerSlot

/-! Seed all three actual search counters after compacting a phase, without
requiring the old counters to survive the contact suffix. The signed journal
already contains the exact number of surviving dummy pairs. -/
namespace WordRAM.Native.Consult.Track.Flow.Fuse.Counter
open Lean.Grind WordRAM Native Ordinary ParityCode PortChart.Exit ForestLine.Executable PortChart.Exit.RoundState.Rotor
open Low32 WordWide
open WordBootAuxCPU (atPC)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000

def compactBasis : Expr := .add (.reg .ti) (.mul (.reg .scale) Low32.Chrono.Tint.Marker.countE)
def compactReals : Expr :=
  .add (.reg .tj) (.mul (.reg .scale) (.add Low32.Chrono.Tint.Marker.countE Low32.Chrono.Tint.Marker.countE))
def compactCode : Cmd := .both (set 8 compactReals)
  (.both (set 7 compactBasis) (set 6 (.reg .tj)))

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s : Sheet F P}
  {b f p : Nat} {H : File b} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}

theorem compact (ok : Ready sc u s) (a : Const H.env)
    (x : atReg H.env .ti s.line.desk.shelf.rows.length)
    (y : atReg H.env .tj (WordOrbit.Address.axes s).length)
    (data : get H.main .gram 5 0 9=s.book.cs.length)
    (space : Small b p) (site : prog.getD p (.ordinary .abort)=.execute false compactCode) :
    let K:=startAt H.main s
    ∃ q, Run C I prog (atPC σ H p) (.step (atPC σ {H with main:=K} (p+1))) q ∧ q≤250 ∧
      Numbers K s (WordOrbit.Address.axes s).length ∧ Frame H.main K := by
  intro K
  let g:=s.line.desk.shelf
  let d:=s.book.cs.length
  have rr : g.rows.length=g.B.length+d := by simp only [g,d,Shelf.rows,List.length_append,(count ok).1]
  have aa : (WordOrbit.Address.axes s).length=g.B.length+g.N.length+(d+d) := full ok
  have smB : Small b g.B.length := y.small.down (by omega)
  have smR : Small b (g.B.length+g.N.length) := y.small.down (by omega)
  have dm : Small b d := y.small.down (by omega)
  have dd : Small b (d+d) := y.small.down (by omega)
  have rfit := nat_fits smR
  have bfit := nat_fits smB
  have tfit := y.fit
  let L := replaceAt H.main 8 (g.B.length+g.N.length)
  let U := replaceAt L 7 g.B.length
  have zr : ∀ h : Mem b, get h .gram 5 0 9=(d:Int) → Eval h H.env Low32.Chrono.Tint.Marker.countE d 32 := by
    intro h e
    rw [←e]
    exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))
  have neg (k:Nat) (hk:Small b k) : Fits b ((-1:Int)*(k:Int)) := by
    unfold Fits Small at *
    omega
  have fdd : Fits b ((d:Int)+(d:Int)) := by rw [←Int.natCast_add];exact nat_fits dd
  have bval : (g.rows.length:Int)+(-1:Int)*d=g.B.length := by rw [rr,Int.natCast_add];omega
  have rval : ((WordOrbit.Address.axes s).length:Int)+(-1:Int)*((d:Int)+(d:Int))=g.B.length+g.N.length := by
    rw [aa]
    simp only [Int.natCast_add]
    omega
  have r : Eval H.main H.env compactReals (g.B.length+g.N.length:Nat) 69 := by
    have z := zr _ data
    have v := Eval.add z z fdd
    have fn : Fits b ((-1:Int)*((d:Int)+(d:Int))) := by rw [←Int.natCast_add]; exact neg _ dd
    rw [Int.natCast_add,←rval]
    exact .add (var_read y) (.mul (var_read a.neg) v fn) (by rw [rval,←Int.natCast_add];exact rfit)
  have zL : get L .gram 5 0 9=(d:Int) := by
    simpa [L,replaceAt,get,WordRAM.put,idx_eq (a.space.down (by decide : 5≤66)),
      idx_eq (a.space.down (by decide : 13≤66))] using data
  have bc : Eval L H.env compactBasis g.B.length 36 := by
    rw [←bval]
    exact .add (var_read x) (.mul (var_read a.neg) (zr _ zL) (neg _ dm)) (by rw [bval];exact bfit)
  have w₁ : Exec H.main H.env (set 8 compactReals) L 115 :=
    .store (a.literal 13 (by decide)) .zero (a.literal 8 (by decide)) r
  have w₂ : Exec L H.env (set 7 compactBasis) U 80 :=
    .store (a.literal 13 (by decide)) .zero (a.literal 7 (by decide)) bc
  have w₃ : Exec U H.env (set 6 (.reg .tj)) K 43 :=
    .store (a.literal 13 (by decide)) .zero (a.literal 6 (by decide)) (var_read y)
  have e : Exec H.main H.env compactCode K (115+(80+43)) := .both w₁ (.both w₂ w₃)
  refine ⟨_,.one (Salary.Gather.putMem space site e),by decide,?_,?_⟩
  · have read {v : Int} (h : Mem b) (z : Fits b v) (k i : Nat) (hk : k≤66) :
        get (WordRAM.put h .gram 13 0 i v) .gram 13 0 k =
        if k=i then v else get h .gram 13 0 k := by
      rw [read_put h _ _ (a.space.down (by decide : 13≤66)) small_zero (a.space.down hk) _ _ _ z]
      simp
    constructor
    · change get (WordRAM.put U .gram 13 0 6 _) .gram 13 0 6=_
      rw [read _ tfit _ _ (by decide),ite_eq_left rfl]
    · change get (WordRAM.put U .gram 13 0 6 _) .gram 13 0 7=_
      rw [read _ tfit _ _ (by decide),ite_eq_right (by decide : 7≠6)]
      change get (WordRAM.put L .gram 13 0 7 _) .gram 13 0 7=_
      rw [read _ bfit _ _ (by decide),ite_eq_left rfl]
    · change get (WordRAM.put U .gram 13 0 6 _) .gram 13 0 8=_
      rw [read _ tfit _ _ (by decide),ite_eq_right (by decide : 8≠6)]
      change get (WordRAM.put L .gram 13 0 7 _) .gram 13 0 8=_
      rw [read _ bfit _ _ (by decide),ite_eq_right (by decide : 8≠7)]
      change get (WordRAM.put H.main .gram 13 0 8 _) .gram 13 0 8=_
      rw [read _ rfit _ _ (by decide),ite_eq_left rfl]
  constructor
  · intro i j k h
    unfold K startAt nextAt replaceAt get WordRAM.put
    repeat' split_ifs <;> first | rfl | omega
  intro q h
  funext i j k
  simp [K,startAt,nextAt,replaceAt,WordRAM.put,h]

#print axioms compact
end WordRAM.Native.Consult.Track.Flow.Fuse.Counter
