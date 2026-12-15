import PortChartMask

/-! Emit both cells per active pair: X and Y−λX. The right destination itself holds the temporary. No precomputed product or shear table is assumed. -/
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


variable {D : Job F P}

structure CopyAt (D : Job F P) (a b : Nat) (x : Ctrl F P) : Prop where
  safe : Shield D x
  seen : Marks D x a (2*b)
  row : x.index 51=a
  col : x.index 52=b
  left : x.index 53=loc D.u a (2*b)
  right : x.index 54=loc D.u a (2*b+1)
  coef : x.index 55=D.coef+b
  dstX : x.index 56=D.sheet.addr (root D.u a) (2*b)
  dstY : x.index 57=D.sheet.addr (root D.u a) (2*b+1)

def emitPair : List Atom := [.add 56 53 6,.prod 57 55 56,.sub 57 54 57]
def bumpPair : List Word :=
  [.inc 52,.inc 53,.inc 53,.inc 54,.inc 54,.inc 55,.inc 56,.inc 56,.inc 57,.inc 57]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem setAgain (x : Ctrl F P) (k : Nat) (a b : F) :
    setF (setF x k a) k b=setF x k b := by
  refine ctrlEq (fun _=>rfl) rfl ?_ rfl rfl
  funext i
  change put (put x.field k a) k b i=put x.field k b i
  unfold put
  split <;> rfl

theorem emitEq (p : CopyAt D a b x) (ha : a<D.u.m) (hb : b<count D.u) :
    after D.sc x emitPair =
    setF (setF x (D.sheet.addr (root D.u a) (2*b)) (X D.u b a))
      (D.sheet.addr (root D.u a) (2*b+1)) (Y D.u b a-PortPivot.amount D.u b*X D.u b a) := by
  let l := D.sheet.addr (root D.u a) (2*b)
  let r := D.sheet.addr (root D.u a) (2*b+1)
  let v := PortPivot.amount D.u b*X D.u b a
  let y := setF x l (X D.u b a)
  let z := setF y r v
  have first : act D.sc x (.add 56 53 6) = y := by
    have h := p.safe.price.regs.seed.2.2.2.2
    rw [act,p.dstX,p.left,h,p.safe.zero,p.safe.raw a ha _ (by omega)]
    change setF x l (X D.u b a+0)=_
    rw [AddCommMonoid.add_zero]
  have q : Shield D y := p.safe.write l (D.sheet.low _ _) _
  have app : y.field (x.index 56)=X D.u b a := by
    rw [p.dstX]
    exact ite_eq_left rfl
  have next : act D.sc y (.prod 57 55 56)=z := by
    change setF y (x.index 57) (y.field (x.index 55)*y.field (x.index 56))=_
    rw [p.dstY,p.coef,q.coef _ hb,app]
  have last : act D.sc z (.sub 57 54 57)=setF y r (Y D.u b a-v) := by
    have s : Shield D z := q.write r (D.sheet.low _ _) _
    have e : z.field (x.index 57)=v := by rw [p.dstY];exact ite_eq_left rfl
    change setF z (x.index 57) (z.field (x.index 54)-z.field (x.index 57))=_
    rw [e,p.right,s.raw a ha _ (by omega),p.dstY]
    exact setAgain y r v _
  rw [emitPair,after,first,after,next,after,last,after]

theorem emitRun (p : CopyAt D a b x) (ha : a<D.u.m) (hb : b<count D.u) :
    ∃ y, Runs D.sc D.u (block emitPair) x y 3 ∧ Shield D y ∧
      Marks D y a (2*b+2) ∧ y.index=x.index := by
  have raw := straight D.sc D.u x emitPair
  rw [emitEq p ha hb] at raw
  have left : X D.u b a=(stage D.u).M (root D.u a) (2*b) := by
    rw [stage_at ha (D.ordinary (by omega)),norm_even D.even hb]
  have right : Y D.u b a-PortPivot.amount D.u b*X D.u b a=
      (stage D.u).M (root D.u a) (2*b+1) := by
    rw [stage_at ha (D.ordinary (by omega)),norm_odd D.even hb]
  have g := p.seen.write (D.colBound (by omega)) _ left
  have q := g.write (D.colBound (by omega)) _ right
  exact ⟨_,raw,(p.safe.write _ (D.sheet.low _ _) _).write _ (D.sheet.low _ _) _,q,rfl⟩

def copyPair := block emitPair ;;ₚ plan bumpPair

theorem copyRun (p : CopyAt D a b x) (ha : a<D.u.m) (hb : b<count D.u) :
    ∃ z, Runs D.sc D.u copyPair x z 13 ∧ CopyAt D a (b+1) z := by
  obtain ⟨y,r,s,m,e⟩ := emitRun p ha hb
  have k : Runs D.sc D.u (plan bumpPair) y (done y bumpPair) 10 := planRun _ _ _ _ (by decide)
  have f : Free 51 y (done y bumpPair) := safePlan _ _ (by decide) (by decide)
  rw [show 2*b+2=2*(b+1) by omega] at m
  refine ⟨_,r.seq k,s.edit f,m.edit f.field,?_,?_,?_,?_,?_,?_,?_⟩
  · change y.index 51=_
    rw [e,p.row]
  · change y.index 52+1=_
    rw [e,p.col]
  · change y.index 53+1+1=_
    rw [e,p.left];unfold loc;omega
  · change y.index 54+1+1=_
    rw [e,p.right];unfold loc;omega
  · change y.index 55+1=_
    rw [e,p.coef];omega
  · change y.index 56+1+1=_
    rw [e,p.dstX];unfold Page.addr;omega
  · change y.index 57+1+1=_
    rw [e,p.dstY];unfold Page.addr;omega

end PortChart
