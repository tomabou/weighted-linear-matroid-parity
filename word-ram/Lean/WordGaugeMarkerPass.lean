import WordGaugeMarkerSlot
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

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Marker
open ParityConnectGate (Below)
variable {D : Nat} {xs : List Nat}

theorem Keys.small (l : Keys h xs) (m : k∈xs) : Small b k := by
  obtain ⟨i,mi,rfl⟩:=List.getElem_of_mem m
  have e:=l.row i mi
  rw [Flat.atAxis,List.getElem?_eq_getElem mi,Option.getD_some] at e
  have fit:Fits b xs[i]:=by rw [←e];exact Subtype.property _
  exact fit

theorem Setup.keep (a : Setup h N s w) (fr : Frame h out 8 18) (sq : Small b 66) :
    Setup out N s w :=
  ⟨fun i mi=>(fr.gr _ (sq.down (by decide)) _ small_zero (by decide) _).trans (a.rows i mi),
   a.idx.keep fr (fun _ m=>a.keys.small m) (sq.down (by decide)) (by decide),
   ⟨(fr.gr _ (sq.down (by decide)) _ small_zero (by decide) _).trans a.keys.count,
    fun j mj=>(fr.gr _ (sq.down (by decide)) _ (sq.down (by decide)) (by decide) _).trans
      (a.keys.row j mj)⟩,a.live,a.room⟩

def Filled (h : Mem b) (s : Frontline F P) (w : Books P) (i : Nat) :=
  ∀d∈s.desk.shelf.axes,
    let t:=s.desk.s.g.block d+1
    get h .gram 8 18 t=value s w t (w.cs.reverse.take i).reverse

theorem clean (a : Const ρ) (len : atReg ρ .terms N) (setup : Setup h N s w) :
    ∃y,Exec h ρ clear y (4+N*79) ∧ Frame h y 8 18 ∧ Filled y s w 0 := by
  have v:∃y,Exec h ρ clear y (4+N*79) ∧ Frame h y 8 18 ∧
      ∀j<N, j<N → get y .gram 8 18 (number s.desk j)=0 := by
    apply GaugeClass.loop len (fun t y=>Frame h y 8 18 ∧
      ∀j<t,j<N→get y .gram 8 18 (number s.desk j)=0) ⟨.id,by simp⟩
    rintro i m y ⟨fr,prior⟩
    have c:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
    have si:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
    have tr:= (setup.keep fr a.space).rows
    obtain ⟨e,_⟩:=trackRead c tr m si (by decide)
    refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) e zero_read,fr.put _ _,?_⟩
    intro j mj l
    have sm : Fits b (number s.desk j) := by rw [←tr _ l];exact Subtype.property _
    rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) (show Small b (number s.desk j) from sm)
      _ _ _ (nat_fits small_zero)]
    split
    · rfl
    next ne=>
      have : j≠i:=by rintro rfl;simp at ne
      exact prior _ (by omega) l
  obtain ⟨y,e,f,all⟩:=v
  refine ⟨y,e,f,?_⟩
  intro i mi
  have u:=all _ (setup.room i mi) (setup.room i mi)
  rw [number,ite_eq_left mi] at u
  exact u

theorem scan (a : Const ρ) (setup : Setup h N s w) (empty : Filled h s w 0)
    (i : Nat) (hi : i≤w.cs.reverse.length) :
    ∃y,Steps h ρ .inner write i y (1+i*409) ∧ Frame h y 8 18 ∧ Filled y s w i := by
  induction i with
  | zero=>exact ⟨h,.start,.id,empty⟩
  | succ i ih=>
    obtain ⟨y,e,f,t⟩:=ih (by omega)
    have len : Fits b w.cs.length:=by rw [←setup.keys.count];exact Subtype.property _
    have si := Small.down (show Small b w.cs.length from len) (show i≤w.cs.length by
      rw [List.length_reverse] at hi;omega)
    have c:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
    obtain ⟨r,bud,fit⟩:=accept c (setup.keep f a.space) (one_bound si) hi
    rw [show 1+(i+1)*409=1+i*409+406+3 by omega]
    refine ⟨_,.step e si (.store (c.literal _ (by decide)) (c.literal _ (by decide)) r bud),
      f.put _ _,?_⟩
    intro j mj
    have m : Fits b (number s.desk j):=by rw [←setup.rows _ (setup.room j mj)];exact Subtype.property _
    rw [number,ite_eq_left mj] at m
    dsimp only
    rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) (show Small b (s.desk.s.g.block j+1) from m)
      _ _ _ fit,List.take_succ_eq_append_getElem hi,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append]
    have eq:=t j mj
    dsimp only at eq
    rw [next,eq]
    split <;> split <;> first|rfl|grind only

theorem all (a : Const ρ) (len : atReg ρ .terms N) (setup : Setup h N x.line x.book)
    (rd : Ready sc u x) :
    ∃y, Exec h ρ mark y (4+N*79+(32+(1+x.book.cs.length*409)+2)) ∧ Frame h y 8 18 ∧
      Stored y x.line := by
  obtain ⟨z,e,f,t⟩:=clean a len setup
  have s:=setup.keep f a.space
  obtain ⟨y,r,g,q⟩:=scan a s t x.book.cs.length (by simp)
  refine ⟨y,.both e (.loop (countAt a s.keys) r),f.trans g,?_⟩
  intro i mi
  have eq:=q i mi
  dsimp only at eq
  rw [←List.length_reverse (as:=x.book.cs),List.take_length,List.reverse_reverse,readout rd] at eq
  exact eq

theorem native (a : Const file.env) (len : atReg file.env .terms N)
    (rows : tracks file.main 0 N (number x.line.desk)) (idx : Index file.main N x.book)
    (keys : Keys file.main x.book.cs) (room : ∀i∈x.line.desk.shelf.axes,i<N)
    (rd : Ready sc u x) (op : Native.fetch prog σ=.execute false mark) :
    ∃y, Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=y}⟩)
      (40+79*N+409*x.book.cs.length) ∧ Frame file.main y 8 18 ∧ Stored y x.line := by
  have hp:=rd.state.mounted.st.escrow
  obtain ⟨y,e,f,t⟩:=all a len ⟨rows,idx,keys,fun _ m=>(hp.axes m).1,room⟩ rd
  refine ⟨y,.one ?_,f,t⟩
  unfold Tick;rw [op,show 40+79*N+409*x.book.cs.length=4+N*79+(32+(1+x.book.cs.length*409)+2)+1 by omega]
  exact .execute e

#print axioms native
end Marker

end Tint
end WordRAM.Native.Low32.Chrono
