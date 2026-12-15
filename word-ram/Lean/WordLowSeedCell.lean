import WordLowSeedGate
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


def diff : Expr := .add (WordBootGate.price .dig) (.mul (.reg .scale) (WordBootGate.price .seen))
def rankDiff : Expr := WordBootPrimaryCPU.diff .hit .outer

theorem branch (s : Start J file.env) (price : Weights J file.main)
    (ri : atReg file.env .outer i) (rj : atReg file.env .dig j)
    (hi : i<J.u.m) (hj : j<lim J.u)
    (room : Small b p) (inst : code.getD p (.ordinary .abort)=.branch diff rankDiff q) :
    Tick C I code (atPC σ file p) (.step (atPC σ file (if accept J i j then q else p+1))) 20 := by
  have a : Eval file.main file.env (WordBootGate.price .dig) (mass file.main j) 4 :=
    .load (var_read rj) zero_read zero_read
  have b₁ : Eval file.main file.env (WordBootGate.price .seen) (mass file.main J.d.line) 4 :=
    .load (var_read s.line) zero_read zero_read
  have v : Fits b (mass file.main J.d.line) :=
    (file.main .digit (idx b J.d.line) (idx b 0) (idx b 0)).property
  have r := price.room j hj _ J.offer.line
  have ev : Eval file.main file.env diff (mass file.main j-mass file.main J.d.line) 11 := by
    rw [Int.sub_eq_add_neg,←Int.neg_one_mul]
    exact .add a (.mul (var_read s.neg) b₁ (by unfold Fits at *;omega)) (by unfold Fits at *;omega)
  have d := s.top.small
  have a' := ri.small
  have eq : Eval file.aux file.env rankDiff ((J.d.top:Int)-i) 5 := by
    have u := WordBootPrimaryCPU.diff_eval file.aux file.env .hit .outer s.neg (by
      rw [s.top,ri]; unfold Fits; unfold Small at *;omega)
    rwa [s.top,ri] at u
  have t : Tick C I code (atPC σ file p)
      (chosen (go σ p) file (mass file.main j-mass file.main J.d.line) ((J.d.top:Int)-i) q) 20 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ p) file (code.getD (idx b p).val _) _ _
    rw [idx_eq room,inst]
    exact .branch ev eq
  unfold chosen at t
  simp only [←price.accepts hi hj] at t
  by_cases yes : accept J i j <;> simpa only [atPC,Ordinary.next,go,idx_eq room,yes,ite_true,ite_false] using t

theorem store (s : Start J file.env) (ri : atReg file.env .outer i) (rj : atReg file.env .dig j)
    {x : Expr} (val : ∀ h,Eval h file.env x v 1)
    (room : Small b p) (inst : code.getD p (.ordinary .abort)=.execute false (write x)) :
    Tick C I code (atPC σ file p)
      (.step (atPC σ {file with main:=update file.main i j v} (p+1))) 39 := by
  have ev : Exec file.main file.env (write x) (update file.main i j v) 38 :=
    .both (.store (s.toConst.literal 7 (by decide)) (var_read rj) zero_read (var_read ri))
      (.store (s.toConst.literal 7 (by decide)) (var_read rj) (var_read s.one) (val _))
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (code.getD (idx b p).val _) _ _
  rw [idx_eq room,inst]
  have t := Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=false) ev
  unfold onward Ordinary.next go at t
  rw [idx_eq room] at t
  exact t

def block (p done : Nat) : List Code :=
  WordBootGate.gateCode p (p+4) done ++ [
    .capture .outer (.reg 1),.capture .dig (.reg 2),
    .branch diff rankDiff (p+9),
    .execute false (write .zero),.ordinary (.jump done),
    .ordinary (.iszero (.ptr 11) (p+12)),
    .execute false (write (.reg .labels)),.ordinary (.jump done),
    .execute false (write (.reg .scale)),.ordinary (.jump done)]

structure Layout (code : List Code) (p done : Nat) : Prop where
  point : ∀ j<14,code.getD (p+j) (.ordinary .abort)=(block p done).getD j (.ordinary .abort)

theorem Layout.gate (h : Layout code p done) : WordBootGate.Gate code p (p+4) done := by
  constructor
  intro j hj
  rw [h.point j (by omega)]
  unfold block List.getD
  rw [List.getElem?_append_left (by exact hj)]

theorem placed (front back : List Code) (done : Nat) :
    Layout (front++block front.length done++back) front.length done :=
  ⟨fun _ hi=>WordBootCell.embedded _ _ _ _ hi⟩

theorem branch_store (layout : Layout code p done) (space : Small b (p+13))
    (s : Start J file.env) (price : Weights J file.main)
    (ri : atReg file.env .outer i) (rj : atReg file.env .dig j)
    (hi : i<J.u.m) (hj : j<lim J.u)
    (left : sample C σ (.ptr 11)=PortPivot.X J.u j i) :
    ∃ q,Run C I code (atPC σ file (p+6)) (.step (atPC σ
      {file with main:=update file.main i j (toward J j i)} done)) q ∧ q≤61 := by
  have r (d : Nat) (hd : d≤13) := space.down (show p+d≤p+13 by omega)
  have br := branch (C:=C) (I:=I) (σ:=σ) s price ri rj hi hj (r 6 (by decide))
    (q:=p+9) (layout.point 6 (by decide))
  unfold toward
  split
  next yes =>
    rw [ite_eq_left yes] at br
    have x := WordBootGate.zeroAt (C:=C) (I:=I) (σ:=σ) (H:=file) (a:=.ptr 11)
      (dest:=p+12) (r 9 (by decide)) (layout.point 9 (by decide))
    rw [left] at x;split
    next eq =>
      rw [ite_eq_left eq] at x
      have q := store (C:=C) (I:=I) (σ:=σ) s ri rj (x:=.reg .scale)
        (fun _=>var_read s.neg) (r 12 (by decide)) (layout.point 12 (by decide))
      exact ⟨61,.more br (.more x (.more q (.one (WordBootAuxCPU.jumpAt space (layout.point 13 (by decide)))))),by decide⟩
    next ne =>
      rw [ite_eq_right ne] at x
      have q := store (C:=C) (I:=I) (σ:=σ) s ri rj (x:=.reg .labels)
        (fun _=>var_read s.one) (r 10 (by decide)) (layout.point 10 (by decide))
      exact ⟨61,.more br (.more x (.more q (.one (WordBootAuxCPU.jumpAt (r 11 (by decide)) (layout.point 11 (by decide)))))),by decide⟩
  next no =>
    rw [ite_eq_right no] at br
    have q := store (C:=C) (I:=I) (σ:=σ) s ri rj (x:=.zero) (fun _=>.zero)
      (r 7 (by decide)) (layout.point 7 (by decide))
    exact ⟨60,.more br (.more q (.one (WordBootAuxCPU.jumpAt (r 8 (by decide)) (layout.point 8 (by decide))))),by decide⟩

theorem Weights_preserve (a : Weights J old) (eq : h .digit=old .digit) : Weights J h := by
  have e : mass h=mass old := by funext j;unfold mass get;rw [eq]
  exact ⟨by rw [e];exact a.order,by rw [e];exact a.room⟩

theorem scanCell (layout : Layout code p done) (space : Small b (p+13))
    (s : Start J file.env) (price : Weights J file.main) (cur : current J file.main i j)
    (hi : i<J.u.m) (hj : j<lim J.u) (pos : Position J.u σ i j k m)
    (left : sample C σ (.ptr 11)=PortPivot.X J.u j i)
    (right : sample C σ (.ptr 12)=PortPivot.Y J.u j i) :
    ∃ out q,Run C I code (atPC σ file p) (.step (atPC σ out done)) q ∧ q≤70 ∧
      Start J out.env ∧ current J out.main i (j+1) ∧ out.main .digit=file.main .digit ∧ out.aux=file.aux := by
  obtain ⟨cost,run,le⟩ := WordBootGate.gate (C:=C) (I:=I) (σ:=σ) (H:=file) layout.gate
    (space.down (by omega))
  rw [left,right] at run
  by_cases on : PortPivot.X J.u j i ≠ 0 ∨ PortPivot.Y J.u j i ≠ 0
  · rw [ite_eq_left on] at run
    have loadI := WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=file)
      (dst:=.outer) (a:=.reg 1) (space.down (show p+4≤p+13 by omega)) (layout.point 4 (by decide))
    have loadJ := WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=save file .outer i)
      (dst:=.dig) (a:=.reg 2) (space.down (show p+5≤p+13 by omega)) (layout.point 5 (by decide))
    rw [pos.row] at loadI
    rw [pos.column] at loadJ
    have start := s.capture i j
    have ri : atReg (save (save file .outer i) .dig j).env .outer i :=
      one_saved (one_bound (s.rank.small.down (Nat.le_of_lt hi))) (by decide)
    have rj : atReg (save (save file .outer i) .dig j).env .dig j :=
      one_bound (s.cols.small.down (Nat.le_of_lt hj))
    obtain ⟨_,part,bill⟩ := branch_store (C:=C) (I:=I) layout space start price ri rj hi hj left
    exact ⟨_,_,run.append (.more loadI (.more loadJ part)),by omega,start,
      cur.advance s on hi hj,update_main (h:=file.main) (i:=i) (j:=j) (v:=toward J j i),rfl⟩
  rw [ite_eq_right on] at run
  exact ⟨_,_,run,by omega,s,cur.skip on,rfl,rfl⟩

#print axioms scanCell
end Gate
end Seed
end WordRAM.Native.Low32
