import WordGaugeFlow
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open WordOrbit.Address (axes)
open WordOrbit.Packed (Dense bound)
open WordRelative.Source
open Ingest (plane Same Grid load cost)
open PortBill (physical)

theorem dense (a : Ready sc u x) (h : Dense (span u) x.book) :
    ∀i,i∈axes x ↔ i<(axes x).length := by
  intro i
  refine ⟨fun m=>bound h a m,?_⟩
  intro lt
  have nd: (axes x).Nodup:= a.state.mounted.st.armed.ready.table.sparse.1
  exact Classical.byContradiction (fun no=>by
    have le := ParityDefect.subset_bound (List.nodup_cons.mpr ⟨no,nd⟩)
      (B:=List.range (axes x).length) (by
        intro j m
        rcases List.mem_cons.mp m with rfl|u
        · exact List.mem_range.mpr lt
        exact List.mem_range.mpr (bound h a u))
    rw [List.length_cons,List.length_range] at le;omega)

structure Copy (ρ : Env b) (N : Nat) (x : Sheet F P) : Prop extends Const ρ where
  cuts : atReg ρ .tj x.book.cs.length
  used : atReg ρ .terms (axes x).length
  room : Small b (N+1)
  cap : atReg ρ .width N
  len : (axes x).length≤N

def grid : Expr := .load .gram (lit 4) (.reg .outer) (inc .inner)
def init := Cmd.both (plane 7 1 .tj .width .zero) (plane 7 1 .tj .terms grid)
def charge (N m t : Nat) := cost 7 1 m N 1 + cost 7 1 m t (9+1+3+1)

theorem clone (a : Ready sc u x) (d : Dense (span u) x.book)
    (src : Flat.Index h x.book (axes x) dir (N+1)) (c : Copy ρ N x) :
    ∃out,Exec h ρ init out (charge N x.book.cs.length (axes x).length) ∧
      Same h out 7 1 N ∧ Index out N x.book := by
  have len:=c.len
  have left (j : Nat) (m : j∈x.book.cs) : j<x.book.cs.length:=List.mem_range.mp (d.1 ▸ m)
  have named (j : Nat) (m : j<x.book.cs.length) : Flat.key x.book j=j := by
    unfold Flat.key
    rw [d.1,List.getElem?_eq_getElem (by simpa using m),List.getElem_range];rfl
  obtain ⟨y,e,fr,z⟩:=load (p:=7) (d:=1) (t:=1) (old:=h) (f:=fun _ _=>0) (e:=.zero)
    c.toConst (by decide) (by decide) c.cuts c.cap (by decide) (by
      rw [Nat.add_comm];exact c.room) (fun _ _ _ _ _ _=>⟨.zero,fits_zero⟩)
  have run : ∃out,Exec y ρ (plane 7 1 .tj .terms grid) out (cost 7 1 x.book.cs.length (axes x).length 14) ∧
      Same y out 7 1 (axes x).length ∧
      Grid out 7 1 x.book.cs.length (axes x).length (fun j i=>bit (x.book.sets j i)) := by
    apply load c.toConst (by decide) (by decide) c.cuts c.used (by decide) (by
      exact c.room.down (by omega))
    intro j mj i mi u keep
    let σ:=bind (bind ρ .outer j) .inner i
    have sc : Const σ:=⟨c.one,c.neg,c.space⟩
    have oj : atReg σ .outer j:=decode (nat_fits (c.cuts.small.down (Nat.le_of_lt mj)))
    have si : atReg σ .inner i:=one_bound (c.used.small.down (Nat.le_of_lt mi))
    have di : Small b (dir i):=c.used.small.down mi
    have ss : Small b 4:=c.space.down (by decide)
    have q:=Eval.load (a:=.gram) (sc.literal (h:=u) (4:Nat) (by decide))
      (var_read oj) (Ingest.Const.incAt sc _ si di)
    change Eval u σ grid (get u .gram 4 j (dir i)) _ at q
    rw [keep.gr _ ss _ _ di (.inl (by decide)),fr.gr _ ss _ _ di (.inl (by decide)),
      src.mask _ mj _ ((dense a d _).mpr mi),named _ mj] at q
    exact ⟨q,by unfold bit;split <;> exact c.fits (by omega)⟩
  obtain ⟨out,r,k,g⟩:=run
  have frame : Same h out 7 1 N:=fr.after ⟨fun _ v _ _ sm e=>k.gr _ v _ _ sm (by omega),k.other⟩
  refine ⟨out,.both e r,frame,?_,?_,?_⟩
  · intro j m
    rw [frame.gr 2 (c.space.down (by decide)) _ 0 small_zero (.inl (by decide)),src.lhs _ (left j m),
      named _ (left j m)]
  · intro j m
    rw [frame.gr 2 (c.space.down (by decide)) _ 1 (c.space.down (by decide)) (.inl (by decide)),
      src.rhs _ (left j m),named _ (left j m)]
  intro j mj i mi
  by_cases l : i<(axes x).length
  · rw [dir,Nat.add_comm]
    exact g _ (left _ mj) _ l
  have off : x.book.sets j i=false:=Bool.eq_false_iff.mpr (fun t=>l ((dense a d _).mp
    (a.state.mounted.st.escrow.toNetwork.loc.scope _ mj _ t)))
  rw [k.gr 7 (c.space.down (by decide)) _ (dir i) (c.cap.small.down mi) (by unfold dir;omega),
    dir,Nat.add_comm,z _ (left _ mj) _ mi,off];rfl


theorem charge_exact (N m t : Nat) :
    charge N m t=8+m*(14+N*26+t*39) := by
  unfold charge cost
  change 4+m*(4+N*26+3)+(4+m*(4+t*39+3))=_
  rw [show 14+N*26+t*39=(4+N*26+3)+(4+t*39+3) by omega,Nat.mul_add m (4+N*26+3) _]
  omega

theorem seedIndex {T : TensorBlocks.Table} (ok : Good T sc u (boot T sc u)) (h : Mem b) (N : Nat) :
    Index h N (seed ok).x.book :=
  ⟨fun _ m=>(nomatch m),fun _ m=>(nomatch m),fun _ m=>nomatch m⟩

#print axioms clone
#print axioms charge_exact
end WordRAM.Native.Low32.Chrono
