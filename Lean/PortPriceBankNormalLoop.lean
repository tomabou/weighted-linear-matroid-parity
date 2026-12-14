import PortPriceBankLive

/-! Iterate ordinary prices from the live pair/anchor directories.
This emits both coordinates for each endpoint once; all completed
output survives each subsequent iteration. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def normalLap := (resolve ;;ₚ normalSign) ;;ₚ (oneOrdinary ;;ₚ block step)
def normalLoop := loop (.le 4 51) normalLap

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P} (D : Job F P)

structure Normal (x0 x : Ctrl F P) (j : Nat) : Prop where
  sources : Sources D x
  cursor : Cursor D x j 0
  fills : Filled D x j
  idx : ∀ i<51, x.index i=x0.index i
  field : x.field=x0.field
  result : x.result=x0.result

omit [Std.IsLinearOrder P] in
theorem preparedOrdinary {j : Nat} (h : j<count D.u) (s : Sources D x)
    (p : Cursor D x j 0) :
    ∃ y, Runs D.sc D.u (resolve ;;ₚ normalSign) x y (8*D.u.m+16) ∧ Fixed x y ∧
      Cursor D y j 0 ∧ Ordinary D y j := by
  have p0 : Pointers D x j :=
    ⟨p.iteration,by simpa using p.source0,by simpa using p.source1,
     by simpa using p.g,by simpa using p.kind,p.two⟩
  obtain ⟨z,run,a,b,t,f,v,r,idx⟩ := resolveRun D s p0 h
  have keep : Fixed x z :=
    ⟨fun i q => idx _ (by omega),f,v,r⟩
  have src := frozenSources D s keep
  have curs := cursor_move D p (fun i h => idx i (by unfold WalkRegs at h; omega))
  obtain ⟨y,g,q⟩ := normalFlags (sc:=D.sc) (u:=D.u) (x:=z)
  have s' := frozenSources D src q.f
  have c' : Cursor D y j 0 := cursor_move D curs
    (fun i h => by unfold WalkRegs at h; exact q.index i (by omega) (by omega))
  have js : z.index 30=D.d.line := src.regs.low _ (by decide)
  have kind' : y.index 62=D.kind j := (q.index _ (by decide) (by decide)).trans t
  have gp := gateBound D j
  have gt : count D.u+gate D.u j < grand D.u := by unfold grand;omega
  have g52 : 16≤y.index 52 := by rw [c'.source0,slot];omega
  have g53 : 16≤y.index 53 := by rw [c'.source1,slot];omega
  have g59 : 16≤y.index 59 := by rw [q.index _ (by decide) (by decide),b,slot];omega
  have mainPrice : read y (ptrs 52 53)=pairPrice D.x j := by
    have small : 0+j<grand D.u := by unfold grand;omega
    simpa using cursorPrice D s' small c'
  have anchorPrice : read y (ptrs 58 59)=pairPrice D.x (count D.u+gate D.u j) :=
    pairedPrice D s' gt ((q.index _ (by decide) (by decide)).trans a)
      ((q.index _ (by decide) (by decide)).trans b)
  have zl := zeroHeader D s'
  have sign₁ : (¬y.index 72≤y.index 2) ↔ j=D.d.line := by
    rw [q.left,curs.iteration,js,zl]
    split <;> simp_all
  have sign₂ : (¬y.index 73≤y.index 2) ↔ j=D.d.line := by
    rw [q.right,curs.iteration,js,zl]
    split <;> simp_all
  exact ⟨y,run.seq g,keep.trans q.f,c',by simpa using c'.target,zl,s'.zero,s'.clock,mainPrice,anchorPrice,
    g52,g53,g59,kind',c'.two,sign₁,sign₂⟩

theorem normalStep {x0 : Ctrl F P} {j : Nat} (h : j<count D.u) (p : Normal D x0 x j) :
    ∃ y, Runs D.sc D.u normalLap x y (8*D.u.m+65) ∧ Normal D x0 y (j+1) := by
  obtain ⟨z,read,f,c,s⟩ := preparedOrdinary D h p.sources p.cursor
  obtain ⟨v,write,commitment⟩ := ordinary_run D h s
  have c' := cursor_move D c (fun i _ => congrFun commitment.index i)
  obtain ⟨y,next,cy,sy⟩ := stepRun D c'
  have prior := reindex D p.fills f.v
  have k := normalExpected D h
  have final : Filled D v (j+1) := commit D prior (by rw [k.1,k.2];exact commitment)
  have source' := keepSources D (frozenSources D p.sources f)
    (fun i _ => congrFun commitment.index i)
    (fun i hi lt => commitment.preserve i hi (.inl (by omega))) commitment.clock commitment.zero
  refine ⟨y,?_,frozenSources D source' sy,cy,reindex D final sy.v,?_,?_,?_⟩
  · exact (read.seq (write.seq next)).mono (by omega)
  · intro i hi
    exact (sy.i i (.inl hi)).trans
      ((congrFun commitment.index i).trans ((f.i i (.inl hi)).trans (p.idx i hi)))
  · exact sy.f.trans (commitment.field.trans (f.f.trans p.field))
  · exact sy.r.trans (commitment.res.trans (f.r.trans p.result))

def normalFee := count D.u*(8*D.u.m+67)+1

theorem normalRun {x0 : Ctrl F P} (p : Normal D x0 x 0) :
    ∃ y, Runs D.sc D.u normalLoop x y (normalFee D) ∧ Normal D x0 y (count D.u) := by
  apply iterate (n:=count D.u) (k:=8*D.u.m+65) (d:=.le 4 51) (body:=normalLap)
    (fun j x => Normal D x0 x j) p
  · intro j lt z a
    refine ⟨?_,normalStep D lt a⟩
    change ¬ z.index 4≤z.index 51
    rw [a.cursor.iteration,a.sources.regs.seed.2.2.2.1]
    omega
  · intro z a
    change z.index 4≤z.index 51
    rw [a.cursor.iteration,a.sources.regs.seed.2.2.2.1]
    exact Nat.le_refl _

end PortChart.PriceBank
