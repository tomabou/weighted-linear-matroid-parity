import WordGaugePlane
/-! Native ingestion of an old mask matrix. The old keys and the old endpoint of each current label are scalar maps, not pair advice. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

structure Config (ρ : Env b) (n m t : Nat) : Prop extends Const ρ where
  spanReg : atReg ρ .old n
  cuts : atReg ρ .tj m
  count : atReg ρ .terms t
  room : Small b (t+1)
  full : n+2*m=t

def dir (i : Nat) := i+1
def bit (a : Bool) : Int := if a then 1 else 0
def mesh (w : Books P) (j i : Nat) := bit (w.sets (Flat.key w j) i)

structure Source (h : Mem b) (w : Books P) (xs : List Nat) : Prop where
  axis : ∀j<xs.length,get h .gram 5 (j+1) 6=dir (atAxis xs j)
  alias : ∀j<w.cs.length,∀i<xs.length,∃ a c : Nat,
    get h .gram 5 (j+1) 5=a ∧ get h .gram 5 (i+1) 0=c ∧
    get h .gram 7 a c=mesh w j i

def inc (r : Reg) : Expr := .add (.reg r) (.reg .labels)
def addr (r : Reg) (k : Nat) : Expr := .load .gram (lit 5) (inc r) (lit k)
def selectOld : Expr := .load .gram (lit 7) (addr .outer 5) (addr .inner 0)
def masks : Cmd := plane 4 1 .tj .terms selectOld
def roster : Cmd := plane 3 0 .terms .labels (addr .outer 6)

theorem Const.incAt (a : Const ρ) (r : Reg) (e : atReg ρ r i)
    (room : Small b (i+1)) : Eval h ρ (inc r) (i+1:Nat) 3 := by
  rw [Int.natCast_add,Int.natCast_one]
  exact .add (var_read e) (var_read a.one) (by
    rw [←Int.natCast_one,←Int.natCast_add];exact nat_fits room)

theorem addrAt (a : Const ρ) (r : Reg) (e : atReg ρ r i) (room : Small b (i+1))
    (k : Nat) (sm : k≤33) : Eval h ρ (addr r k) (get h .gram 5 (i+1) k) (11+3+(1+2*k)+1) :=
  .load (a.literal _ (by decide)) (Const.incAt a r e room) (a.literal _ (by omega))

def shape (xs : List Nat) (i _j : Nat) : Int := dir (atAxis xs i)

theorem readAxes (c : Config ρ n w.cs.length xs.length)
    (s : Source h w xs) (dim : ∀i∈xs,i<xs.length) :
    ∃ y,Exec h ρ roster y (cost 3 0 xs.length 1 28) ∧
      Same h y 3 0 1 ∧ Grid y 3 0 xs.length 1 (shape xs) := by
  apply load c.toConst (by decide) (by decide) c.count c.one (by decide) (c.space.down (by decide))
  intro j mj i mi g keep
  let σ := bind (bind ρ .outer j) .inner i
  have sc : Const σ := ⟨c.one,c.neg,c.space⟩
  have sj : atReg σ .outer j := decode (nat_fits (c.count.small.down (Nat.le_of_lt mj)))
  have e := addrAt (h:=g) sc _ sj (c.room.down (by omega)) 6 (by decide)
  rw [keep.gr 5 (c.space.down (by decide)) _ _ (c.space.down (by decide)) (.inl (by decide)),s.axis j mj] at e
  exact ⟨e,nat_fits (c.room.down (Nat.add_le_add_right (Nat.le_of_lt (dim _ (Flat.axis_mem mj))) _))⟩

theorem readMasks (c : Config ρ n w.cs.length xs.length)
    (s : Source h w xs) (frame : Same h old 3 0 1) :
    ∃ y,Exec old ρ masks y (cost 4 1 w.cs.length xs.length 58) ∧
      Same old y 4 1 xs.length ∧ Grid y 4 1 w.cs.length xs.length (mesh w) := by
  apply load c.toConst (by decide) (by decide) c.cuts c.count (by decide) (c.room.down (by omega))
  intro j mj i mi g keep
  let σ := bind (bind ρ .outer j) .inner i
  have sc : Const σ := ⟨c.one,c.neg,c.space⟩
  have sj : atReg σ .outer j := decode (nat_fits (c.cuts.small.down (Nat.le_of_lt mj)))
  have si : atReg σ .inner i := decode (nat_fits (c.count.small.down (Nat.le_of_lt mi)))
  have a := addrAt (h:=g) sc _ sj (c.room.down (by have := c.full;omega)) 5 (by decide)
  have d := addrAt (h:=g) sc _ si (c.room.down (by omega)) 0 (by decide)
  obtain ⟨r,l,eq,el,bits⟩:=s.alias j mj i mi
  have pre (j i : Nat) (small : i≤6) : get g .gram 5 j i=get h .gram 5 j i := by
    have sk : Small b i := c.space.down (by omega)
    rw [keep.gr 5 (c.space.down (by decide)) _ _ sk (.inl (by decide)),
      frame.gr 5 (c.space.down (by decide)) _ _ sk (.inl (by decide))]
  rw [pre _ _ (by decide),eq] at a
  rw [pre _ _ (by decide),el] at d
  have sl : Small b l := by
    let z := h .gram (idx b 5) (idx b (i+1)) (idx b 0)
    exact (show atReg (fun _=>z) .labels l from el).small
  have val := Eval.load (a:=.gram) (sc.literal (h:=g) (7:Nat) (by decide)) a d
  rw [keep.gr 7 (c.space.down (by decide)) _ _ sl (.inl (by decide)),
    frame.gr 7 (c.space.down (by decide)) _ _ sl (.inl (by decide)),bits] at val
  refine ⟨val,?_⟩
  unfold mesh bit;split
  · exact c.one.fit
  exact fits_zero

#print axioms readAxes
#print axioms readMasks
end WordRAM.Native.Low32.Ingest
