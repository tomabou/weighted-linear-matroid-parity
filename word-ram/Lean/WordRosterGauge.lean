import WordRosterSide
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

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



def census (n body : Expr) : Expr:=.fold .dig .blk n (.add (.reg .blk) body)

theorem tally (room : Small b xs.length) (size : Eval h ρ a₀ xs.length k)
    (each : ∀j<xs.length,∀z:Int,
       Billable h (bind2 ρ .dig .blk j z) a₁ (pick (atAxis xs j)).toNat p) :
    Billable h ρ (census a₀ a₁) (xs.filter pick).length (k+3+(p+5)*xs.length) := by
  have go (i : Nat) (le : i≤xs.length) :
      ∃t, Iter h ρ .dig .blk (.add (.reg .blk) a₁) i ((xs.take i).filter pick).length t ∧
          t≤1+(p+5)*i:=by
    induction i with
    | zero=>simp only [List.take_zero,List.filter_nil,List.length_nil];exact ⟨_,.start,by omega⟩
    | succ i ih=>
      obtain ⟨q,r,bill⟩:=ih (by omega)
      have cap (j : Nat) : Fits b ((xs.take j).filter pick).length:=
        nat_fits (room.down (by
          have t:=List.length_filter_le pick (xs.take j)
          rw [List.length_take] at t;omega))
      obtain ⟨t,u,v⟩:=each i le ((xs.take i).filter pick).length
      have step : ((xs.take (i+1)).filter pick).length=((xs.take i).filter pick).length+
          (pick (atAxis xs i)).toNat:=by
        rw [List.take_add_one,List.getElem?_eq_getElem (show i<xs.length from le),Cash.axis_eq le]
        simp only [Option.toList_some,List.filter_append,List.length_append,List.filter_cons,List.filter_nil]
        cases pick xs[i] <;>simp
      have lim:=cap (i+1)
      rw [step,Int.natCast_add] at lim ⊢
      exact ⟨_,.step r (room.down (by omega)) (cap i)
        (.add (var_read (accumulator (cap i))) u lim),by rw [Nat.mul_succ];omega⟩
  obtain ⟨t,q,r⟩:=go _ (Nat.le_refl _)
  rw [List.take_length] at q
  exact ⟨_,.fold size q,by omega⟩

/-- Test a signed difference D in [−n,n] by equality against 1…n.
  One extra outer fold ensures the expensive producer for D is evaluated only once. -/
def indicator : Expr:=.test
  (.add (.reg .hit) (.mul (.reg .scale) (.add (.reg .dig) (.reg .labels))))
  (.reg .labels) .zero

def positive (d : Expr) : Expr:=.fold .seen .hit (lit 2)
    (.test (.reg .seen) d (census (.reg .old) indicator))

theorem yesCount (v : Int) (n : Nat) (le : v≤n) :
    ((List.range n).filter (fun j : Nat=>decide (v=(j:Int)+1))).length=(decide (0<v)).toNat := by
  by_cases gt : 0<v
  · let j:=v.toNat-1
    have eq : (fun i : Nat=>decide (v=(i:Int)+1))=(fun i : Nat=>decide (i=j)):=by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff,decide_eq_true_iff]
      unfold j;omega
    have mem : j∈List.range n:=List.mem_range.mpr (by unfold j;omega)
    rw [eq,decide_eq_true gt]
    have q:=(List.nodup_range (n:=n)).filter (fun i=>decide (i=j))
    have e : ((List.range n).filter (fun j' => decide (j'=j))).Perm [j]:=by
      apply (List.perm_ext_iff_of_nodup q (by simp)).mpr
      intro a; simp;intro e;rw [e];exact List.mem_range.mp mem
    exact e.length_eq
  have no : ((List.range n).filter (fun j : Nat=>decide (v=(j:Int)+1)))=[]:=by
    apply List.filter_eq_nil_iff.mpr;intro i _;simp;omega
  rw [no,decide_eq_false gt];rfl

#print axioms tally
#print axioms yesCount

theorem sign (a : Const ρ) (room : Small b (2*n)) (bound : atReg ρ .old n)
    (val : Billable h (bind2 ρ .seen .hit 0 0) e v p) (lo : -(n:Int)≤v) (hi : v≤n) :
    Billable h ρ (positive e) (decide (0<v)).toNat (p+22+14*n) := by
  obtain ⟨q,r,le⟩:=val
  have ok : Fits b v:= room.down (by omega)
  let δ:=bind2 ρ .seen .hit 1 v
  let pred:=fun i : Nat=>decide (v=(i:Int)+1)
  have rd : Eval h δ (.reg .old) (List.range n).length 1:=by
    rw [List.length_range];exact var_read bound
  have iter (j : Nat) (mj : j<(List.range n).length) (z : Int) :
      Billable h (bind2 δ .dig .blk j z) indicator (pred (atAxis (List.range n) j)).toNat 9:=by
    rw [Cash.axis_eq mj,List.getElem_range]
    rw [List.length_range] at mj
    have idx : atReg (bind2 δ .dig .blk j z) .dig j:=counter (room.down (by omega)) (by decide)
    have got : atReg (bind2 δ .dig .blk j z) .hit v:=WordRAM.saved (accumulator ok) (by decide) (by decide)
    have one : atReg (bind2 δ .dig .blk j z) .labels 1:=a.one
    have neg : atReg (bind2 δ .dig .blk j z) .scale (-1):=a.neg
    have yes : Eval h (bind2 δ .dig .blk j z)
        (.add (.reg .hit) (.mul (.reg .scale) (.add (.reg .dig) (.reg .labels))))
        (v+ -1*(j+1:Int)) 7:=
      .add (var_read got) (.mul (var_read neg) (.add (var_read idx) (var_read one)
        (room.down (by omega))) (room.down (by omega))) (room.down (by omega))
    unfold pred
    by_cases eq : v=(j:Int)+1
    · rw [decide_eq_true eq]
      rw [show v+ -1*(j+1:Int)=0 by omega] at yes
      exact ⟨_,.yes yes (var_read one),by decide⟩
    rw [decide_eq_false eq]
    exact ⟨_,.no yes (by omega) zero_read,by decide⟩
  obtain ⟨l,y,cost⟩:=tally (room.down (by rw [List.length_range];omega)) rd iter
  rw [List.length_range] at cost
  unfold pred at y
  rw [yesCount v n hi] at y
  have r₀ : atReg (bind2 ρ .seen .hit 0 0) .seen (0:Nat):=counter small_zero (by decide)
  have r₁ : atReg δ .seen (1:Nat):=counter (a.space.down (by decide)) (by decide)
  refine ⟨_,.fold (k:=2) (a.literal _ (by decide))
    (.step (.step .start small_zero fits_zero (.yes (var_read r₀) r))
       (a.space.down (by decide)) ok (.no (var_read r₁) (by decide) y)),?_⟩
  change 5+(1+(1+q+1)+3+(1+l+1)+3)+2≤_
  omega

#print axioms sign

end Roster
end Salary
end WordRAM.Native.Low32

