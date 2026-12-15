import WordAuditNest
import WordAuditIntake
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}

def safe (x y:Nat) := x≠8 ∨ y<22 ∨ 24<y
structure Kept (h a:Mem b):Prop where
  block:∀x,Small b x→∀y,Small b y→safe x y→∀i,get a .gram x y i=get h .gram x y i
  others:∀r,r≠.gram→a r=h r
theorem Kept.id:Kept h h:=⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Kept.trans (u:Kept h a) (v:Kept a y):Kept h y:=
  ⟨fun _ x _ z e i=>(v.block _ x _ z e i).trans (u.block _ x _ z e i),
   fun _ e=>(v.others _ e).trans (u.others _ e)⟩

def unchanged (h a:Mem b) (p:Nat):=
  ∀x,Small b x→∀y,Small b y→x≠8 ∨ y≠p→∀i,get a .gram x y i=get h .gram x y i

theorem outside (p i:Nat) (v:Int) : unchanged h (put h .gram 8 p i v) p:=by
  intro x sx y sy ne t
  have e:¬(x=8 ∧ y=p ∧ (idx b t).val=i):=by omega
  simp [WordRAM.get,WordRAM.put,idx_eq sx,idx_eq sy,e]

theorem save (i:Nat) (v:Int) (lo:22≤p) (hi:p≤24) :Kept h (put h .gram 8 p i v):=by
  constructor
  · intro x sx y sy ok
    exact outside p i v x sx y sy (by unfold safe at ok;omega)
  intro r ne
  funext x y z
  simp [WordRAM.put,ne]

def Axis (h:Mem b) (N:Nat) (f:Nat→Bool) :=
  ∀i<N,get h .gram 8 22 i=bit (f i)
def fill (e:Expr):=Cmd.loop .ti (.reg .width) (.store .gram (lit 8) (lit 22) (.reg .ti) e)
structure Through (h a:Mem b) :Prop extends Kept h a where
  frame:unchanged h a 22

theorem Through.step (u:Through h a) (i:Nat) (v:Int):Through h (put a .gram 8 22 i v):=
  ⟨u.toKept.trans (save _ _ (by decide) (by decide)),
    fun x sx y sy ne j=>(outside _ _ _ x sx y sy ne j).trans (u.frame x sx y sy ne j)⟩

variable {e:Expr} {f:Nat→Bool}
structure Front (h a:Mem b) (f:Nat→Bool) (n:Nat):Prop extends Through h a where
  done:Axis a n f
  rest:∀i,Small b i→n≤i→get a .gram 8 22 i=get h .gram 8 22 i

theorem Front.step (v:Front h a f n) (c:Const ρ) (sm:Small b n):
    Front h (put a .gram 8 22 n (bit (f n))) f (n+1):=by
  have ok:Fits b (bit (f n)):=c.fits (by unfold bit;split <;> omega)
  have live:=c.space
  refine ⟨v.toThrough.step _ _,?_,?_⟩
  · intro i hi
    rw [read_put _ _ _ (live.down (by decide)) (live.down (by decide)) (sm.down (by omega)) _ _ _ ok]
    by_cases eq:i=n
    · subst i;simp
    rw [ite_eq_right (by simp [eq])]
    exact v.done i (by omega)
  intro i si lt
  rw [read_put _ _ _ (live.down (by decide)) (live.down (by decide)) si _ _ _ ok,
    ite_eq_right (by simp [show i≠n by omega])]
  exact v.rest i si (by omega)

theorem fill_ok (c:Const ρ) (width:atReg ρ .width N)
    (run:∀i<N,∀a,Front h a f i→∃q,Eval a (bind ρ .ti i) e (bit (f i)) q ∧ q≤d) :
    ∃y q,Exec h ρ (fill e) y q ∧ Through h y ∧ Axis y N f ∧ q≤4+N*(d+67):=by
  have path (n:Nat) (hn:n≤N) :
      ∃a q,Steps h ρ .ti (.store .gram (lit 8) (lit 22) (.reg .ti) e) n a q ∧
        Front h a f n ∧ q≤1+n*(d+67):=by
    induction n with
    | zero=>exact ⟨h,_,.start,⟨⟨.id,fun _ _ _ _ _ _=>rfl⟩,by simp [Axis],fun _ _ _=>rfl⟩,by simp⟩
    | succ i ih=>
      obtain ⟨a,p,prev,v,le⟩:=ih (by omega)
      obtain ⟨q,ev,limit⟩:=run i hn a v
      have small:=width.small.down (show i≤N by omega)
      have a':Const (bind ρ .ti i):=⟨c.one,c.neg,c.space⟩
      have mark:atReg (bind ρ .ti i) .ti i:=one_bound small
      have command:Exec a (bind ρ .ti i) (.store .gram (lit 8) (lit 22) (.reg .ti) e)
          (put a .gram 8 22 i (bit (f i))) (17+45+1+q+1):=
        .store (a'.literal _ (by decide)) (a'.literal _ (by decide)) (var_read mark) ev
      exact ⟨_,_,.step prev small command,v.step c small,by rw [Nat.succ_mul];omega⟩
  obtain ⟨a,q,assess,v,le⟩:=path N (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read width) assess,v.toThrough,v.done,by omega⟩

#print axioms fill_ok
end WordAudit.Nest
