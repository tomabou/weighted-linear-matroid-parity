import PortEpochStripeGate

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

variable {fake : Bool}

theorem separate {xs ys : List Nat} (h : Raw x X (xs++ys)) :
    Raw x X xs ∧ Raw x (X+xs.length) ys := by
  induction xs generalizing X with
  | nil => exact ⟨trivial,h⟩
  | cons i xs ih =>
    rw [List.cons_append] at h
    have t:=ih h.2
    rw [List.length_cons,show X+(xs.length+1)=X+1+xs.length by omega]
    exact ⟨⟨h.1,t.1⟩,t.2⟩

theorem rawCopy (h : Raw x X xs) (e : ∀j,X≤j→y.index j=x.index j) : Raw y X xs := by
  induction xs generalizing X with
  | nil => trivial
  | cons i xs ih => exact ⟨(e _ (by omega)).trans h.1,ih h.2 (fun _ l=>e _ (by omega))⟩

theorem reverseCases {C : List Nat→Prop} (xs : List Nat)
    (nil : C []) (snoc : ∀as i, C as→C (as++[i])) : C xs := by
  have a : ∀ys : List Nat, C ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons i ys ih =>
      rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using a xs.reverse

def loopFee (N k : Nat) := k*(9*N+29)+1

theorem loopDownRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (s : Full t u R k ys x) (space : xs.length+ys.length≤physical u.n)
    (lo : output u.n R≤X) (beg : x.index 22=X) (endAt : x.index 23=X+xs.length)
    (raw : Raw x X xs) (small : ∀i∈xs,i<physical u.n) :
    ∃ y,Runs sc u (loopDown k fake) x y (loopFee (physical u.n) xs.length) ∧
      Trail t u R k x y ∧ Full t u R k ((xs.filter (selected u fake))++ys) y := by
  induction xs using reverseCases generalizing x ys with
  | nil =>
    have stop : test x (.le 23 22) := by rw [test,beg,endAt,List.length_nil];omega
    rw [loopFee,List.length_nil,Nat.zero_mul]
    exact ⟨_,Runs.stop _ _ stop _,(Quiet.id x).trail b.pos b.floor,s⟩
  | snoc xs i ih =>
    rw [List.length_append,List.length_singleton] at endAt space ⊢
    have go : ¬test x (.le 23 22) := by rw [test,beg,endAt];omega
    have low : 128≤X:=by have := b.floor;unfold output at lo;omega
    obtain ⟨pre,last⟩:=separate raw
    have room : ys.length<physical u.n:=by omega
    have word : x.index (X+xs.length)=i:=last.1
    have step:=small i (List.mem_append_right _ (by simp))
    obtain ⟨z,v,f,g,r,d⟩:=pieceRun (fake:=fake) sc b bound s room (by omega)
      (by omega) word step
    have raw' : Raw z X xs:= rawCopy pre (fun j h=>f.same _ (by unfold safe;omega) (.inr (by omega)))
    have size : xs.length+(([i].filter (selected u fake))++ys).length≤physical u.n:=by
      have l:=List.length_filter_le (selected u fake) [i]
      rw [List.length_singleton] at l
      rw [List.length_append];omega
    obtain ⟨y,t,a,c⟩:=ih (b.next f) g size (r.trans beg) d raw'
      (fun j h=>small j (List.mem_append_left _ h))
    refine ⟨_,(Runs.again go v t).mono ?_,f.link a,?_⟩
    · unfold loopFee;rw [Nat.add_mul,Nat.one_mul];omega
    rw [List.filter_append,List.append_assoc]
    exact c

#print axioms loopDownRun
end PortStrips.Restart

