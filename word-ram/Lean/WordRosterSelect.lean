import WordRosterScore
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



def ordered : Expr:=.load .gram (lit 5) (.add (.reg .outer) (.reg .labels)) (lit 5)
def keep (yes : Bool) : Expr:=.test (totalAt (label 2 .outer))
  (if yes then .zero else .reg .labels) (if yes then .reg .labels else .zero)
def choose (yes : Bool) : Cmd:=.loop .outer (.reg .inner) (emit 5 (label 2 .outer) (keep yes))
def reorder : Cmd:=.both (clear 5) (.both (choose true) (choose false))

theorem regNext (a : Registers ρ H u) (j : Nat) : Registers (bind ρ .outer j) H u:=
  ⟨⟨a.one,a.neg,a.space⟩,a.rows,a.cols,a.keys,a.bound,a.room⟩

theorem splitReal (a : Registers ρ H u) (src : SourceAt old H u N) (r : H.Contact sc u)
    (yes : Bool) :
    Segment old ρ 5 H.ledger.cs id (fun k=> if yes then hits H k else !hits H k)
      (label 2 .outer) (keep yes) 36 (11+265*span u) := by
  intro j mj g s
  have h:=keepSource src a.space s
  have idx : atReg (bind ρ .outer j) .outer j:=one_bound (a.keys.small.down (by omega))
  have loc : Locate g j (atAxis H.ledger.cs j) (label 2 .outer):=by
    intro ξ ok t
    exact ⟨_,lookup ok t src.keys (by decide) mj s,by decide⟩
  have size : Small b (atAxis H.ledger.cs j):=by
    have eq:=src.keys j mj
    have fit : Fits b (get old .gram 14 2 j):=(old _ _ _ _).property
    rw [eq] at fit;exact fit
  refine ⟨loc _ (regNext a j).toConst idx,size,?_⟩
  obtain ⟨n,⟨t,v,m⟩,eq⟩:=weight (regNext a j) h r loc idx (Flat.axis_mem mj)
  have one : atReg (bind ρ .outer j) .labels 1:=a.one
  dsimp only
  by_cases z:n=0
  · rw [Bool.eq_false_iff.mpr (fun u=>eq.mpr u z)]
    subst n
    cases yes
    · exact ⟨_,.yes v (var_read one),by omega⟩
    exact ⟨_,.yes v zero_read,by omega⟩
  rw [eq.mp z]
  cases yes
  · exact ⟨_,.no v (by omega) zero_read,by omega⟩
  exact ⟨_,.no v (by omega) (var_read one),by omega⟩

theorem writeOrder (a : Registers ρ H u) (src : SourceAt old H u N) (r : H.Restart sc u routes) :
    ∃g fee,Exec old ρ reorder g fee ∧ fee≤33+2*((180+265*span u)*H.ledger.cs.length) ∧
      Same old g 5 5 1 ∧ Tape g 5 (reserve H.board).cs := by
  obtain ⟨g₀,e₀,s₀,t₀⟩:=reset a.toConst (show 5≤9 by decide) old
  obtain ⟨g₁,p₁,e₁,l₁,s₁,t₁⟩:=walk a.toConst (by decide) t₀ (a.room.down
    (by simp;omega)) s₀ (splitReal a src r.contact true) (var_read a.keys)
  have len:=List.length_filter_le (fun k=>hits H k) H.ledger.cs
  obtain ⟨g₂,p₂,e₂,l₂,s₂,t₂⟩:=walk a.toConst (by decide) t₁ (a.room.down
    (by simp;omega)) s₁ (splitReal a src r.contact false) (var_read a.keys)
  refine ⟨_,_,.both e₀ (.both e₁ e₂),?_,s₂,?_⟩
  · rw [show 36+(11+265*span u)+133=180+265*span u by omega] at l₁ l₂
    omega
  simpa [partition r,touched,stable] using t₂

theorem orderedAt (a : Registers ρ H u) (r : H.Restart sc u routes)
    (t : Tape old 5 (reserve H.board).cs) (mj : j<(reserve H.board).cs.length)
    (s : Same old h 5 7 1) :
    Locate h j (atAxis (reserve H.board).cs j) ordered := by
  intro ξ ok idx
  have l:=count r
  have step : Eval h ξ (.add (.reg .outer) (.reg .labels)) (j+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read idx) (var_read (show atReg ξ .labels (1:Nat) from ok.one))
      (by rw [←Int.natCast_add];exact nat_fits (a.keys.small.down (by omega)))
  rw [←t.data j mj,←s.gr 5 (a.space.down (by decide)) _ _ (a.space.down (by decide)) (.inr (.inl (by decide)))]
  exact ⟨_,.load (ok.literal 5 (by decide)) step (ok.literal 5 (by decide)),by decide⟩

def orient : Cmd:=.both (clear 7) (.loop .outer (.reg .inner) (emit 7 (swapAt ordered) (.reg .labels)))

theorem writeTurns (a : Registers ρ H u) (src : SourceAt old H u N) (r : H.Restart sc u routes)
    (t : Tape old 5 (reserve H.board).cs) :
    ∃g fee,Exec old ρ orient g fee ∧ fee≤33+(177+544*span u)*H.ledger.cs.length ∧
      Same old g 5 7 1 ∧ Tape g 7 ((reserve H.board).cs.map (fun k=>(flip H k).toNat)) := by
  have n:=count r
  have spec : Segment old ρ 7 (reserve H.board).cs (fun k=>(flip H k).toNat) (fun _=>true)
      (swapAt ordered) (.reg .labels) (43+544*span u) 1:=by
    intro j mj g s
    have m : atAxis (reserve H.board).cs j∈H.ledger.cs:=
      r.contact.annotation.rosterOrder.mem_iff.mp (Flat.axis_mem mj)
    dsimp only
    rw [direction r m]
    have idx : atReg (bind ρ .outer j) .outer j:=one_bound (a.keys.small.down (by omega))
    refine ⟨swapAtRun (regNext a j) (keepSource src a.space s) r.contact
      (orderedAt a r t mj s) idx m,?_,_,var_read (regNext a j).one,by decide⟩
    apply a.space.down
    cases rotate H _<;>decide
  obtain ⟨g₀,e₀,s₀,t₀⟩:=reset a.toConst (show 7≤9 by decide) old
  have num : Eval g₀ ρ (.reg .inner) (reserve H.board).cs.length 1:=by rw [n];exact var_read a.keys
  obtain ⟨g,p,ev,le,sg,tg⟩:=walk a.toConst (by decide) t₀ (a.room.down (by simp;omega)) s₀ spec num
  have keepAll : (reserve H.board).cs.filter (fun _=>true)=(reserve H.board).cs:=List.filter_eq_self.mpr (by simp)
  rw [n,show 43+544*span u+1+133=177+544*span u by omega] at le
  rw [keepAll,List.nil_append] at tg
  exact ⟨_,_,.both e₀ ev,by omega,sg,tg⟩

#print axioms writeOrder
#print axioms writeTurns

end Roster
end Salary
end WordRAM.Native.Low32

