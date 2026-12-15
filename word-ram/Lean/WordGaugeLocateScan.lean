import WordGaugeLocate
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

namespace Locate
open Reopen
open ParityDefect (single)
open ParityBud (ends)

variable {g₁ : ForestLine.Executable.Shelf F} {routes : Nat→List Nat} {origin : Lex P}

open Archive (count)
variable {c : Cursor sc u}


def cutE := Expr.load .gram (lit 4) (.reg .seen) (inc .inner)
def rootE := Expr.add (.reg .blocks) (inc .seen)
def firstE := Expr.test (.reg .hit) (.test cutE .zero rootE) (.reg .hit)
def identE := Expr.fold .seen .hit (.reg .tj) firstE
def hereE := Expr.test (readAt 3) .zero (.test identE freeE identE)
def body := cell 0 hereE
def locate := Cmd.loop .inner (.reg .terms) body

structure Slots (h : Mem b) (c : Cursor sc u) (N r : Nat) : Prop where
  idx : Flat.Index h (after c).book (Flat.axes (after c)) dir r
  live : Present h N (Flat.axes (after c))

structure Setup (ρ : Env b) (u : Input F P) (N t : Nat) : Prop extends Const ρ where
  len : atReg ρ .terms N
  root : atReg ρ .blocks (grand u)
  num : atReg ρ .tj t
  room : Small b (grand u+t)

theorem maskScan (a : Setup ρ u N (Archive.count c)) (ix : Slots h c N r)
    (si : atReg ρ .inner i) (mi:i∈Flat.axes (after c)) (lt : i<N)
    (n : Nat) (lim : n≤Archive.count c) :
    ∃q,Iter h ρ .seen .hit firstE n (ident u (after c).book i n) q ∧ q≤1+32*n := by
  induction n with
  | zero=>exact ⟨_,.start,by decide⟩
  | succ n ih=>
    let w:=(after c).book
    let id:=ident u w i n
    have sm:=a.num.small.down (show n≤Archive.count c by omega)
    have sid:Small b id:=a.room.down (by have:=bound u w i n;unfold id;omega)
    obtain ⟨_,pre,fee⟩:=ih (by omega)
    let e:=bind2 ρ .seen .hit n id
    have cn:Const e:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
    have idx:atReg e .inner i:=saved si (by decide) (by decide)
    have left:atReg e .seen n:=counter sm (by decide)
    have right:atReg e .hit id:=accumulator (nat_fits sid)
    have root:atReg e .blocks (grand u):=saved a.root (by decide) (by decide)
    have ln : n<(after c).book.cs.length:=by
      rw [show (after c).book.cs.length=(Flat.baseBook c).cs.length from List.length_map _]
      exact lim
    have mask : Reads h e cutE (if w.sets n i then 1 else 0) := by
      have entry:=ix.idx.mask _ ln i mi
      rw [Flat.key_dense c ln] at entry
      unfold w;rw [←entry]
      exact .raw (.load (cn.literal _ (by decide)) (var_read left)
        (Ingest.Const.incAt cn _ idx (a.len.small.down lt))) (by decide)
    have here: Reads h e rootE (grand u+n+1:Nat):=by
      rw [Nat.add_assoc,Int.natCast_add]
      exact .raw (.add (var_read root)
        (Ingest.Const.incAt cn _ left (a.num.small.down lim))
        (by rw [←Int.natCast_add];exact nat_fits (a.room.down (by omega)))) (by decide)
    have rd:=Reads.reg (h:=h) right
    have step: Reads h e firstE (ident u w i (n+1)):=by
      rw [succ]
      change Reads h e firstE ↑(if id=0 then _ else id)
      split
      next zero=>
        rw [zero,Int.natCast_zero] at rd
        apply rd.yes
        split
        next hit=> rw [ite_eq_left hit] at mask;exact mask.no (by decide) here
        next no=> rw [ite_eq_right no] at mask;exact mask.yes .zero
      next ne=> exact rd.no (by omega) rd
    obtain ⟨_,ev,le⟩:=step
    have : load firstE≤29:=by decide
    exact ⟨_,.step pre sm (nat_fits sid) ev,by omega⟩


def rate (N k : Nat) := 90+16*N+70*k

theorem resolve (a : Setup ρ u N (Archive.count c)) (ix : Slots h c N r)
    (si : atReg ρ .inner i) (lt : i<N) :
    ∃q,Eval h ρ hereE (number (after c).line.desk i) q ∧
      q+25≤rate N (Archive.count c) ∧ Small b (number (after c).line.desk i) := by
  have act:=read8 (h:=h) a.toConst si (p:=3) (by decide)
  rw [ix.live _ lt] at act
  obtain ⟨_,ev,v⟩:=act
  have entry : load (readAt 3)≤28:=by decide
  have size : (after c).book.cs.length=Archive.count c:= List.length_map _
  have rst:=(WordRelative.Source.cycle c).1.restart
  have eq : (if ident u (after c).book i (Archive.count c)=0 then i/2+1 else
      ident u (after c).book i (Archive.count c))=Reopen.block u (after c).book i+1 := by
    rw [←size]
    exact actual (Compact.ready rst).force (WordOrbit.Packed.renew c) rst.present.even i
  by_cases live:i∈Flat.axes (after c)
  · rw [ite_eq_left live] at ev
    rw [number,ite_eq_left live]
    change ∃q,Eval h ρ hereE (Reopen.block u (after c).book i+1:Nat) q ∧
      q+25≤rate N (Archive.count c) ∧ Small b (Reopen.block u (after c).book i+1)
    rw [←eq]
    obtain ⟨q,eval,cost⟩:=maskScan a ix si live lt _ (Nat.le_refl _)
    have scan:=Eval.fold (var_read a.num) eval
    unfold rate
    split
    next bare=>
      rw [bare,Int.natCast_zero] at scan
      obtain ⟨z,hv,le⟩:=half (h:=h) a.toConst si.small
      have small:Small b (i/2+1):=a.len.small.down (by omega)
      have free : Eval h ρ freeE (i/2+1:Nat) (1+z+2+1+1):=by
        rw [Int.natCast_add]
        exact Eval.add (p:=1+z+2) (q:=1) (.fold (var_read si) hv) (var_read a.one) (by simpa using nat_fits small)
      exact ⟨_,.no ev (by decide) (.yes scan free),by omega,small⟩
    next ne=>
      exact ⟨_,.no ev (by decide) (.no scan (by omega) scan),by omega,
        a.room.down (bound _ _ _ _)⟩
  rw [ite_eq_right live] at ev
  rw [number,ite_eq_right live]
  exact ⟨_,.yes ev .zero,by unfold rate;omega,small_zero⟩

theorem Slots.shift (p : Slots h c N r) (fr : Frame h out 8 0) (s:Small b 66) : Slots out c N r :=
  ⟨Archive.preserve (Archive.saved fr) s p.idx,
    fun i hi=>(fr.gr _ (s.down (by decide)) _ (s.down (by decide)) (.inr (by decide)) _).trans (p.live i hi)⟩

theorem native (a : Setup file.env u N (Archive.count c)) (ix : Slots file.main c N r)
    (code : Native.fetch prog σ=.execute false locate) :
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤5+rate N (Archive.count c)*N ∧ Frame file.main z 8 0 ∧
      tracks z 0 N (number (after c).line.desk) ∧ Slots z c N r := by
  have aux (k:Nat) (le:k≤N) :
      ∃z q,Steps file.main file.env .inner body k z q ∧ q≤1+rate N (Archive.count c)*k ∧
      Frame file.main z 8 0 ∧ tracks z 0 k (number (after c).line.desk) := by
    induction k with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega⟩
    | succ k ih=>
      obtain ⟨h,_,prev,fee,fr,tr⟩:=ih (by omega)
      have v:Setup (bind file.env .inner k) u N (Archive.count c):=
        ⟨⟨a.one,a.neg,a.space⟩,a.len,a.root,a.num,a.room⟩
      have sm:=a.len.small.down (show k≤N by omega)
      have atK:atReg (bind file.env .inner k) .inner k:=one_bound sm
      obtain ⟨_,ev,f,sz⟩:=resolve v (ix.shift fr a.space) atK le
      refine ⟨_,_,.step prev sm (.store (v.literal _ (by decide)) (v.literal _ (by decide))
        (var_read atK) ev),?_,fr.put _ _,?_⟩
      · rw [Nat.mul_succ]
        simp only [Int.cast_ofNat_Int] at *
        omega
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with past|rfl
      · rw [read_put _ _ _ (a.space.down (by decide)) small_zero (a.len.small.down (by omega))
          _ _ _ (nat_fits sz),ite_eq_right (by simp [Nat.ne_of_lt past])]
        exact tr _ past
      exact WordRAM.written (a.space.down (by decide)) small_zero sm (nat_fits sz)
  obtain ⟨z,q,run,fee,fr,t⟩:=aux _ (Nat.le_refl _)
  refine ⟨z,1+q+2+1,.one ?_,by omega,fr,t,ix.shift fr a.space⟩
  unfold Tick;rw [code]
  exact .execute (.loop (var_read a.len) run)

#print axioms native
end Locate
end Tint
end WordRAM.Native.Low32.Chrono
