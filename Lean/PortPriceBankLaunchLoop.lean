import PortPriceBankNormalLoop

/-! Iterate all launch/root slots in their original row order. The
sign flags are determined by the two recorded pivot rows. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def launchLap := setLaunch ;;ₚ oneLaunch ;;ₚ block step
def launchLoop := loop (.le 0 51) launchLap

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P} (D : Job F P)

structure InLaunch (x0 x : Ctrl F P) (j : Nat) : Prop where
  sources : Sources D x
  cursor : Cursor D x j (count D.u)
  fills : Filled D x (count D.u+j)
  idx : ∀ i<51, x.index i=x0.index i
  field : x.field=x0.field
  result : x.result=x0.result

omit [Std.IsLinearOrder P] in
theorem resetRun {x0 : Ctrl F P} (p : Normal D x0 x (count D.u)) :
    ∃ y, Runs D.sc D.u (block resetCursor) x y 1 ∧ InLaunch D x0 y 0 := by
  let y := after D.sc x resetCursor
  have f (i : Nat) (e : i≠51) : y.index i=x.index i := by
    simp [y,resetCursor,after,act,setI,put,e]
  have g : Fixed x y := ⟨fun i hi => f i (by omega),rfl,rfl,rfl⟩
  have c := p.cursor
  have c' : Cursor D y 0 (count D.u) := by
    refine ⟨rfl,?_,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
    · simpa using (f 52 (by decide)).trans c.source0
    · simpa using (f 53 (by decide)).trans c.source1
    · simpa using (f 54 (by decide)).trans c.target.a0
    · simpa using (f 55 (by decide)).trans c.target.a1
    · simpa using (f 56 (by decide)).trans c.target.b0
    · simpa using (f 57 (by decide)).trans c.target.b1
    · simpa using (f 60 (by decide)).trans c.g
    · simpa using (f 61 (by decide)).trans c.kind
    · simpa using (f 64 (by decide)).trans c.two
  exact ⟨y,straight D.sc D.u x resetCursor,frozenSources D p.sources g,c',
    by simpa using reindex D p.fills g.v,fun i hi => (f i (by omega)).trans (p.idx i hi),
    g.f.trans p.field,g.r.trans p.result⟩

omit [Std.IsLinearOrder P] in
theorem prepareLaunch {j : Nat} (h : j<D.u.m) (s : Sources D x) (p : Cursor D x j (count D.u)) :
    ∃ y, Runs D.sc D.u setLaunch x y 9 ∧ Fixed x y ∧ Cursor D y j (count D.u) ∧ Launch D y j := by
  let w := after D.sc x launchSetup
  have w' (i : Nat) (e : i≠62) : w.index i=x.index i := by
    simp [w,launchSetup,after,act,setI,put,e]
  have fixed : Fixed x w := ⟨fun i hi => w' i (by omega),rfl,rfl,rfl⟩
  have c := cursor_move D p (fun i hi => w' i (by unfold WalkRegs at hi;omega))
  obtain ⟨y,a,b⟩ := launchFlags (sc:=D.sc) (u:=D.u) (x:=w)
  have k := cursor_move D c (fun i h => by unfold WalkRegs at h; exact b.index i (by omega) (by omega))
  have all := fixed.trans b.f
  have s' := frozenSources D s all
  have pos : count D.u+j < grand D.u := by unfold grand;omega
  have l (i : Nat) (hi : i<37) : w.index i=x.index i := fixed.i i (.inl (by omega))
  have stop := zeroHeader D s'
  refine ⟨y,(straight D.sc D.u x launchSetup).seq a,all,k,
    ⟨k.target,s'.zero,s'.clock,cursorPrice D s' pos k,
      by rw [k.source0,slot];omega,by rw [k.source1,slot];omega,
      by rw [b.index _ (by decide) (by decide)];rfl,k.two,?_,?_⟩⟩
  · have a31 : x.index 31=D.d.top := s.regs.low _ (by decide)
    have a32 : x.index 32=D.d.mate := s.regs.low _ (by decide)
    rw [b.left,stop,c.iteration,l 31 (by decide),l 32 (by decide),a31,a32]
    split <;> simp_all <;> assumption
  · rw [b.right,stop]; exact Nat.le_refl _


omit [Std.IsLinearOrder P] in
theorem launchStep {x0 : Ctrl F P} {j : Nat} (hj : j<D.u.m) (p : InLaunch D x0 x j) :
    ∃ y, Runs D.sc D.u launchLap x y 48 ∧ InLaunch D x0 y (j+1) := by
  obtain ⟨z,pre,g,c,sign⟩ := prepareLaunch D hj p.sources p.cursor
  obtain ⟨v,write,r⟩ := launch_write D hj sign
  have c' := cursor_move D c (fun i _ => congrFun r.index i)
  obtain ⟨y,stepper,k,f⟩ := stepRun D c'
  have old := reindex D p.fills g.v
  have target := launchExpected D hj
  have fresh := commit D old (by rw [target.1,target.2];exact r)
  have s' := keepSources D (frozenSources D p.sources g) (fun i _ => congrFun r.index i)
    (fun i h b => r.preserve i h (.inl (by omega))) r.clock r.zero
  refine ⟨y,(pre.seq (write.seq stepper)),frozenSources D s' f,k,?_,?_,?_,?_⟩
  · simpa [Nat.add_assoc] using reindex D fresh f.v
  · intro i hi
    exact (f.i _ (.inl hi)).trans ((congrFun r.index i).trans ((g.i _ (.inl hi)).trans (p.idx i hi)))
  · exact f.f.trans (r.field.trans (g.f.trans p.field))
  · exact f.r.trans (r.res.trans (g.r.trans p.result))

def launchFee := 50*D.u.m+1

omit [Std.IsLinearOrder P] in
theorem launchRun {x0 : Ctrl F P} (p : InLaunch D x0 x 0) :
    ∃ y, Runs D.sc D.u launchLoop x y (launchFee D) ∧ InLaunch D x0 y D.u.m := by
  apply (show ∃ y, Runs D.sc D.u (loop (.le 0 51) launchLap) x y
    (D.u.m*(48+2)+1) ∧ InLaunch D x0 y D.u.m from ?_).imp
    (fun y h => ⟨h.1.mono (by unfold launchFee;omega),h.2⟩)
  apply iterate (n:=D.u.m) (k:=48) (d:=.le 0 51) (body:=launchLap)
    (fun j y => InLaunch D x0 y j) p
  · intro j hj z k
    refine ⟨?_,launchStep D hj k⟩
    change ¬ z.index 0≤z.index 51
    rw [k.sources.regs.seed.1,k.cursor.iteration];omega
  · intro z k
    change z.index 0≤z.index 51
    rw [k.sources.regs.seed.1,k.cursor.iteration]
    exact Nat.le_refl _

end PortChart.PriceBank
