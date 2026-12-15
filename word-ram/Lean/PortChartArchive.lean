import PortChartIndex

/-! Six persistent words are written from live launch registers. In particular, dimensions are not reconstructed from unconstrained RAM at termination. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table}

/-- The signed pass may consume the old descriptor and supplementary space but never the low 51 registers. -/
structure Low (x y : Ctrl F P) : Prop where
  keep : ∀ i<51, y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem Low.refl (x : Ctrl F P) : Low x x := ⟨fun _ _=>rfl,rfl,rfl,rfl⟩
theorem Low.trans (h : Low x y) (k : Low y z) : Low x z :=
  ⟨fun _ hi=>(k.keep _ hi).trans (h.keep _ hi),k.field.trans h.field,
    k.val.trans h.val,k.res.trans h.res⟩
theorem Free.low (h : Free 51 x y) : Low x y :=
  ⟨fun _ hi=>h.ix _ (.inl hi),h.field,h.val,h.res⟩
end

def serialize : List Nat → Cmd
  | [] => skip
  | i::is => block [.save 51 i,.inc 51] ;;ₚ serialize is

structure Packed (x : Ctrl F P) (a : Nat) (is : List Nat) (y : Ctrl F P) : Prop where
  low : Low x y
  cursor : y.index 51=a+is.length
  data : ∀ i<is.length, y.index (a+i)=x.index (is.getD i 0)
  lower : ∀ i, 100≤i → i<a → y.index i=x.index i

theorem serializeRun (sc : Scalars P) (u : Input F P) (is : List Nat)
    (sources : ∀ i∈is, i<51) (s : x.index 51=a) (big : 100≤a) :
    ∃ y, Runs sc u (serialize is) x y (2*is.length) ∧ Packed x a is y := by
  induction is generalizing x a with
  | nil => exact ⟨x,Runs.skip _ _ _,Low.refl _,s,fun _ h=>by simp at h,fun _ _ _=>rfl⟩
  | cons i is ih =>
    let w := after sc x [.save 51 i,.inc 51]
    have advance : w.index 51=a+1 := by
      simp only [w,after,act,key,s,ite_true,ite_eq_right (show 51≠a by omega)]
    have low : Low x w := by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro j hj
      simp only [w,after,act,key,s,ite_eq_right (show j≠51 by omega),ite_eq_right (show j≠a by omega)]
    have self : w.index a=x.index i := by
      simp only [w,after,act,key,s,ite_true,ite_eq_right (show a≠51 by omega)]
    have sub : ∀ i∈is,i<51 := fun j hj=>sources j (List.mem_cons_of_mem _ hj)
    obtain ⟨y,r,p⟩ := ih sub advance (by omega)
    refine ⟨y,((straight sc u x [.save 51 i,.inc 51]).seq r).mono ?_,low.trans p.low,?_,?_,?_⟩
    · simp only [List.length_cons,List.length_nil];omega
    · rw [p.cursor,List.length_cons];omega
    · intro k hk
      cases k with
      | zero => exact (p.lower a big (by omega)).trans self
      | succ k =>
        have ht : k<is.length := by simp at hk;exact hk
        have aux : is.getD k 0<51 := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
          exact sub _ (List.getElem_mem ht)
        rw [show a+k.succ=a+1+k by omega,p.data k ht,low.keep _ aux]
        rfl
    · intro j l h
      rw [p.lower j l (by omega)]
      simp only [w,after,act,key,s,ite_eq_right (show j≠51 by omega),ite_eq_right (show j≠a by omega)]

def metadata : List Nat := [1,4,30,31,32,0]
def storeInfo (t : Table) := seek t 37 ;;ₚ serialize metadata

theorem infoRun (t : Table) (p : MapRegs D x) :
    ∃ y, Runs D.sc D.u (storeInfo t) x y (seekFee D.u.n+12) ∧ Low x y ∧
      y.index 51=flags t D.u.n ∧ Manifest t D.u D.d y := by
  obtain ⟨w,v,q,h⟩ := seekRun t 37 D.sc D.u (n:=D.u.n) p.n
  have ok : ∀ i∈metadata,i<51 := by simp [metadata]
  obtain ⟨y,k,f⟩ := serializeRun D.sc D.u metadata ok h (archiveMin _ D.positive)
  have a := p.move (y:=w) (fun i hi=>q.low.keep _ (by omega))
  refine ⟨y,v.seq k,q.low.trans f.low,f.cursor,
    (f.data 0 (by decide)).trans a.seed.2.1,
    (f.data 1 (by decide)).trans a.seed.2.2.2.1,
    (f.data 2 (by decide)).trans (a.low 30 (by decide)),
    (f.data 3 (by decide)).trans (a.low 31 (by decide)),
    (f.data 4 (by decide)).trans (a.low 32 (by decide)),
    (f.data 5 (by decide)).trans a.seed.1⟩

end PortChart
