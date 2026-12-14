import PortSeatInverse
/-! Entire alias pre-indexing loop, including the unassigned sentinel value N. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)

structure Inverse (x y : Ctrl F P) (U I V W i : Nat) : Prop where
  keep : ∀j,j<11 ∨ 18<j→j<I ∨ I+i≤j→j<V ∨ V+i≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  ids : ∀j<i,y.index (I+j)=U+x.index (W+j)
  live : ∀j<i,y.index (V+j)=1

theorem Inverse.step (h : Inverse x y U I V W i)
    (l : Scatter y z I V i) (lo : 49≤I) (mid : I+i<V) (hi : V+i<W)
    (d : z.index (I+i)=U+y.index (W+i)) (e : z.index (V+i)=1) :
    Inverse x z U I V W (i+1) := by
  refine ⟨fun j f p b=>(l.keep _ f (by omega) (by omega)).trans (h.keep _ f (by omega) (by omega)),
    l.field.trans h.field,l.val.trans h.val,l.res.trans h.res,?_,?_⟩
  · intro j s
    by_cases eq : j=i
    · subst j;rw [d,h.keep _ (by omega) (by omega) (by omega)]
    rw [l.keep _ (by omega) (by omega) (by omega),h.ids _ (by omega)]
  intro j s
  by_cases eq : j=i
  · subst j;exact e
  rw [l.keep _ (by omega) (by omega) (by omega),h.live _ (by omega)]

theorem prepareRun (sc : Scalars P) (u : Input F P)
    (p : Pegs x N B J E A T U I V O) (base : x.index 12=W)
    (lo : 49≤I) (mid : I+N≤V) (hi : V+N≤W) (fit : ∀i<N,x.index (W+i)≤N) :
    ∃y,Runs sc u prepare x y (N*(N*4+12)+5) ∧
      Inverse x y U I V W N ∧ Pegs y N B J E A T U I V O := by
  let v:=after sc x [.mov 13 28,.mov 14 29,.lit 15 0,.lit 16 1]
  have g : Runs sc u preload x v 4:=straight sc u x _
  let Inv (i : Nat) (y : Ctrl F P) := Rolling y U I V W i ∧ Inverse x y U I V W i
  have start : Inv 0 v := by
    refine ⟨⟨base,p.lookup,p.visible,rfl,rfl,p.raw⟩,
      ?_,rfl,rfl,rfl,fun _ e=>False.elim (by omega),fun _ e=>False.elim (by omega)⟩
    intro i l _ _
    simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  have step (i) (s : i<N) (y : Ctrl F P) (c : Inv i y) :
      ¬test y (.le 1 15) ∧ ∃z,Runs sc u install y z (N*4+10) ∧ Inv (i+1) z := by
    have a : y.index (W+i)≤N := by
      rw [c.2.keep _ (by omega) (by omega) (by omega)]
      exact fit i s
    obtain ⟨z,r,m,l,d,e⟩:=installRun sc u c.1 lo (by omega) a
    refine ⟨?_,z,r,l,c.2.step m lo (by omega) (by omega) d e⟩
    rw [test,c.1.spot,c.2.keep _ (by omega) (by omega) (by omega),p.dim];omega
  have done (y) (c : Inv N y) : test y (.le 1 15) := by
    rw [test,c.1.spot,c.2.keep _ (by omega) (by omega) (by omega),p.dim];exact Nat.le_refl _
  obtain ⟨y,q,f⟩:=iterate Inv start step done
  exact ⟨y,(g.seq q).mono (by change 4+(N*(N*4+12)+1)≤_;omega),f.2,
    p.next (fun _ l=>f.2.keep _ (by omega) (by omega) (by omega))⟩

theorem beginRun (sc : Scalars P) (u : Input F P) (t : Table)
    (dim : x.index 1=physical u.n) (z : PortGauge.Trim.Words x (control t u.n) p₀)
    (log : x.index (control t u.n+17)=p₀.A) :
    ∃y,Runs sc u (begin t) x y (physical u.n*(physical u.n*6+65)+38) ∧
      Untouched x y 10 35 ∧
      Pegs y (physical u.n) p₀.B p₀.J p₀.E p₀.A p₀.T (scratch p₀.T (physical u.n))
        (scratch p₀.T (physical u.n)+physical u.n) (scratch p₀.T (physical u.n)+2*physical u.n)
        (strips p₀.T (physical u.n)) ∧ y.index 12=p₀.T+physical u.n := by
  obtain ⟨v,g,q,e⟩:=decodeRun sc u t dim z log
  obtain ⟨a,d,f⟩:=reverseRun sc u e.dim e.map
  obtain ⟨y,r,h,p,l⟩:=openRun sc u e f
  refine ⟨y,((g.seq d).seq r).mono ?_,⟨?_,h.field.trans (f.field.trans q.field),
    h.val.trans (f.val.trans q.val),h.res.trans (f.res.trans q.res)⟩,p,l⟩
  · simp only [Nat.mul_add];omega
  intro i m
  rw [h.same _ (by omega),f.keep _ (by omega) (by omega) (by omega) (by omega),q.same _ (by omega)]
#print axioms Inverse.step
#print axioms prepareRun
#print axioms beginRun

end PortSeat
