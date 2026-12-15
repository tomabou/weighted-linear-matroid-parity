import WordGaugeArchiveCell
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

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}
variable {xs ys : List Nat}

structure Delta (h out : Mem b) (j : Nat) : Prop where
  gr : ∀p,Small b p→∀k,Small b k→(p≠15 ∨ k≠j)→(p≠8 ∨ k≠20)→∀i,get out .gram p k i=get h .gram p k i
  other : ∀a,a≠.gram→out a=h a

theorem Delta.id : Delta h h j:=⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Delta.left (p : Frame h out 15 j) : Delta h out j:=
  ⟨fun _ sp _ sk ne _=>p.gr _ sp _ sk ne,p.other⟩
theorem Delta.both (p : Frame h old 15 j) (q : Frame old out 8 20) : Delta h out j:=
  ⟨fun _ sp _ sk a d i=>(q.gr _ sp _ sk d i).trans (p.gr _ sp _ sk a i),
    fun _ e=>(q.other _ e).trans (p.other _ e)⟩
theorem Delta.trans (p : Delta h old j) (q : Delta old out j) : Delta h out j:=
  ⟨fun _ sp _ sk a d i=>(q.gr _ sp _ sk a d i).trans (p.gr _ sp _ sk a d i),
    fun _ e=>(q.other _ e).trans (p.other _ e)⟩

theorem Stationary.shift (p : Stationary h N c j) (s : Small b 66) (sj : Small b j)
    (d : Delta h out j) : Stationary out N c j:=
  ⟨fun _ mi=>(d.gr _ (s.down (by decide)) _ (s.down (by decide)) (.inl (by decide)) (.inr (by decide)) _).trans
      (p.live _ mi),
   (d.gr _ (s.down (by decide)) _ sj (.inl (by decide)) (.inl (by decide)) _).trans p.apex,
   fun _ mi=>(d.gr _ (s.down (by decide)) _ sj (.inl (by decide)) (.inl (by decide)) _).trans (p.mask _ mi),
   fun _ mi=>(d.gr _ (s.down (by decide)) _ sj (.inl (by decide)) (.inl (by decide)) _).trans (p.before _ mi),p.scope⟩

theorem visibleNext (ord : prefixOK c xs j ys) (p : Stationary h N c j)
    (v : Visible h c xs i) (f : Annotated h c j i)
    (a : Const ρ) (len : atReg ρ .terms N) (slot : atReg ρ .ti j)
    (idx : atReg ρ .inner i) (lt : i<N) :
    Reads h ρ updateVisible (bit (light c (xs++[fromCut c j]) i)) := by
  rw [flipVisible ord]
  apply (region p a len slot idx lt).ite
  · intro on
    rw [ite_eq_left on,←f]
    exact readCell a (by decide) slot idx (len.small.down lt)
  intro off
  rw [off,ite_eq_right (by decide),←v]
  exact read8 a idx (by decide)

def row (h : Mem b) (c : Cursor sc u) (j i : Nat) :=
  put h .gram 15 j (dir i) (bit (decide (i∈(after c).routes j)))
def result (h : Mem b) (c : Cursor sc u) (xs : List Nat) (j i : Nat) :=
  put (row h c j i) .gram 8 20 i (bit (light c (xs++[fromCut c j]) i))

theorem pairStep (ord : prefixOK c xs j ys) (p : Stationary h N c j) (v : Visible h c xs i)
    (a : Const ρ) (len : atReg ρ .terms N) (slot : atReg ρ .ti j)
    (pick : atReg ρ .tj (winner c xs j)) (idx : atReg ρ .inner i) (lt : i<N) :
    let z:=result h c xs j i
    (∃d,Exec h ρ cycleCmd z d ∧ d+3≤600) ∧ Delta h z j ∧
    Visible z c (xs++[fromCut c j]) i ∧ Annotated z c j i ∧
    ∀m<N,m≠i→get z .gram 8 20 m=get h .gram 8 20 m ∧
      get z .gram 15 j (dir m)=get h .gram 15 j (dir m) := by
  have sj:=slot.small
  have si : Small b (dir i):=len.small.down lt
  have x : Frame h (row h c j i) 15 j := Frame.id.put _ _
  have y : Frame (row h c j i) (result h c xs j i) 8 20:= Frame.id.put _ _
  have fresh : Annotated (row h c j i) c j i:=WordRAM.written (a.space.down (by decide)) sj si (fit a _)
  have still : Visible (row h c j i) c xs i:=(x.gr _ (a.space.down (by decide)) _ (a.space.down (by decide))
    (.inl (by decide)) _).trans v
  obtain ⟨_,run,l⟩:=annotation ord p v a len slot pick idx lt
  obtain ⟨_,step,r⟩:=visibleNext ord (p.shift a.space sj (.left x)) still fresh a len slot idx lt
  refine ⟨⟨_,.both (.store (a.literal _ (by decide)) (var_read slot) (Ingest.Const.incAt a _ idx si) run)
      (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read idx) step),?_⟩,
    .both x y,WordRAM.written (a.space.down (by decide)) (a.space.down (by decide)) idx.small (fit a _),
    (y.gr _ (a.space.down (by decide)) _ sj (.inl (by decide)) _).trans fresh,?_⟩
  · have : load update+load updateVisible≤490:=by decide
    omega
  intro m mm ne
  have sm:Small b m:=len.small.down (by omega)
  have dm:Small b (dir m):=len.small.down mm
  constructor
  · unfold result
    rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) sm _ _ _ (fit a _),
      ite_eq_right (by simp [ne])]
    exact x.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (.inl (by decide)) _
  rw [y.gr _ (a.space.down (by decide)) _ sj (.inl (by decide))]
  unfold row
  rw [read_put _ _ _ (a.space.down (by decide)) sj dm _ _ _ (fit a _),ite_eq_right (by simp [dir,ne])]

theorem native (ord : prefixOK c xs j ys) (p : Stationary file.main N c j)
    (v : ∀i<N,Visible file.main c xs i)
    (a : Const file.env) (len : atReg file.env .terms N) (slot : atReg file.env .ti j)
    (pick : atReg file.env .tj (winner c xs j))
    (code : Native.fetch prog σ=.execute false archiveCmd) :
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤5+600*N ∧ Delta file.main z j ∧ (∀i<N,Visible z c (xs++[fromCut c j]) i) ∧
      ∀i<N,Annotated z c j i := by
  have aux (k : Nat) (l : k≤N) : ∃z d,Steps file.main file.env .inner cycleCmd k z d ∧
      d≤1+600*k ∧ Delta file.main z j ∧
      (∀i<k, Visible z c (xs++[fromCut c j]) i ∧ Annotated z c j i) ∧
      (∀i<N,k≤i→Visible z c xs i) := by
    induction k with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ lt=>by omega,fun _ mi _=>v _ mi⟩
    | succ k ih=>
      obtain ⟨z,d,s,lim,f,w,rest⟩:=ih (by omega)
      let r:=bind file.env .inner k
      have const:Const r:=⟨a.one,a.neg,a.space⟩
      have si:Small b k:=len.small.down (by omega)
      obtain ⟨⟨t,op,fee⟩,delta,u,y,other⟩:=
        pairStep ord (p.shift a.space slot.small f) (rest k l (Nat.le_refl _)) const len slot pick (one_bound si) l
      refine ⟨_,_,.step s si op,by omega,f.trans delta,?_,?_⟩
      · intro i mi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with lt|rfl
        · have e:=other i (by omega) (by omega)
          exact ⟨e.1.trans (w i lt).1,e.2.trans (w i lt).2⟩
        exact ⟨u,y⟩
      intro i mi hi
      exact (other i mi (by omega)).1.trans (rest i mi (by omega))
  obtain ⟨z,d,s,l,f,t,_⟩:=aux N (Nat.le_refl _)
  refine ⟨z,1+(1+d+2),.one ?_,by omega,f,fun _ mi=>(t _ mi).1,fun _ mi=>(t _ mi).2⟩
  unfold Tick;rw [code,show 1+(1+d+2)=1+d+2+1 by omega]
  exact .execute (.loop (var_read len) s)

def initial := Cmd.loop .inner (.reg .terms) (cell 20 (.reg .labels))
theorem startVisible (a : Const ρ) (len : atReg ρ .terms N) (h : Mem b) (c : Cursor sc u) :
    ∃z,Exec h ρ initial z (4+N*64) ∧ Frame h z 8 20 ∧ ∀i<N, Visible z c [] i := by
  apply GaugeClass.loop len (fun k z=>Frame h z 8 20 ∧ ∀i<k,Visible z c [] i)
    ⟨.id,fun _ l=>by omega⟩
  rintro i mi z ⟨f,r⟩
  have v:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have ix:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
  refine ⟨_,.store (v.literal _ (by decide)) (v.literal _ (by decide)) (var_read ix) (var_read v.one),
    f.put _ _,?_⟩
  intro k mk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mk) with lt|rfl
  · unfold Visible
    rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) (len.small.down (by omega))
      _ _ _ v.one.fit,ite_eq_right (by simp [Nat.ne_of_lt lt])]
    exact r k lt
  exact WordRAM.written (a.space.down (by decide)) (a.space.down (by decide)) ix.small v.one.fit

#print axioms startVisible
#print axioms native

end Archive

end Tint
end WordRAM.Native.Low32.Chrono
