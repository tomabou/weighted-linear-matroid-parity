import PortChartIndex

/-! Commit from the live index-status bank to the low field vector. The source and destination are distinct banks; every status is freshly copied, without requiring status bits to be literal 0 or 1. -/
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


open TensorBlocks (Table)
variable {t : Table} {d : Bid}

structure Closing (t : Table) (u : Input F P) (x : Ctrl F P) (j : Nat) (y : Ctrl F P) : Prop where
  width : y.index 1=u.g
  zero : y.index 2=0
  cursor : y.index 3=j
  count : y.index 4=ParityPriceDigits.count u
  ptr : y.index 51=flags t u.n+j
  high : ∀ i, 100≤i → y.index i=x.index i
  empty : y.result=[]
  data : ∀ k<j, y.field k≠0 ↔ x.index (flags t u.n+k)≠0

def openRead : List Atom :=
  [.get 1 51,.inc 51,.get 4 51,.inc 51,.inc 51,.inc 51,.inc 51,.inc 51,.lit 2 0,.lit 3 0]

theorem openReadRun (sc : Scalars P) (p : Manifest t u d x) (empty : x.result=[])
    (f : Free 51 x y) (s : y.index 51=archive t u.n) (hn : 0<u.n) :
    ∃ z, Runs sc u (block openRead) y z 10 ∧ Closing t u x 0 z := by
  have big := archiveMin t hn
  have a : y.index (y.index 51)=u.g := by
    rw [s,f.ix _ (.inr big),p.width]
  have b : (setI (setI y 1 (y.index (y.index 51))) 51 (y.index 51+1)).index (y.index 51+1)=count u := by
    rw [s,key,ite_eq_right (by omega),key,ite_eq_right (by omega),f.ix _ (.inr (by omega)),p.pairs]
  refine ⟨_,straight sc u y openRead,a,rfl,rfl,b,?_,?_,f.res.trans empty,fun _ h=>by omega⟩
  · change y.index 51+1+1+1+1+1+1=_
    rw [s,flags]
  · intro i h
    simp only [openRead,after,act,key,ite_eq_right (show i≠1 by omega),ite_eq_right (show i≠2 by omega),
      ite_eq_right (show i≠3 by omega),ite_eq_right (show i≠4 by omega),ite_eq_right (show i≠51 by omega)]
    exact f.ix _ (.inr h)

def convert := fork (.le 52 2) (block [.sub 3 3 3]) (block [.one 3])

theorem convertRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (zero : x.index 2=0) :
    ∃ z, Runs sc u convert x z 3 ∧ z.index=x.index ∧ z.result=x.result ∧
      (z.field (x.index 3)≠0 ↔ x.index 52≠0) ∧
      ∀ i, i≠x.index 3 → z.field i=x.field i := by
  by_cases h : x.index 52=0
  · have e : x.field (x.index 3)-x.field (x.index 3)=0 := by grind
    refine ⟨_,(Runs.yes (d:=.le 52 2) (by rw [test,h,zero];omega)
      (straight sc u x [.sub 3 3 3]) (block [.one 3])).mono (by decide),rfl,rfl,?_,fun _ ne=>ite_eq_right ne⟩
    change put x.field (x.index 3) (x.field (x.index 3)-x.field (x.index 3)) (x.index 3)≠0 ↔ _
    rw [put,ite_eq_left rfl,e,h]
    simp
  · refine ⟨_,Runs.no (d:=.le 52 2) (by rw [test,zero];omega)
      (straight sc u x [.one 3]) (block [.sub 3 3 3]),rfl,rfl,?_,fun _ ne=>ite_eq_right ne⟩
    change put x.field (x.index 3) 1 (x.index 3)≠0 ↔ _
    rw [put,ite_eq_left rfl]
    exact ⟨fun _=>h,fun _=>by grind⟩

def closeOne := block [.get 52 51] ;;ₚ convert ;;ₚ block [.inc 3,.inc 51]

theorem closeOneRun (sc : Scalars P) (hn : 0<u.n) (p : Closing t u x j y) :
    ∃ z, Runs sc u closeOne y z 6 ∧ Closing t u x (j+1) z := by
  let w := after sc y [.get 52 51]
  have a : w.index 52=x.index (flags t u.n+j) := by
    change y.index (y.index 51)=_
    rw [p.ptr,p.high _ (by have := archiveMin t hn;unfold flags;omega)]
  have c : w.index 3=j := p.cursor
  obtain ⟨z,r,e,b,h,k⟩ := convertRun sc u w p.zero
  rw [c,a] at h
  rw [c] at k
  refine ⟨_,(straight sc u y [.get 52 51]).seq (r.seq (straight sc u z [.inc 3,.inc 51])),
    ?_,?_,?_,?_,?_,?_,b.trans p.empty,?_⟩
  · exact (congrFun e 1).trans p.width
  · exact (congrFun e 2).trans p.zero
  · exact congrArg (·+1) ((congrFun e 3).trans p.cursor)
  · exact (congrFun e 4).trans p.count
  · exact congrArg (·+1) ((congrFun e 51).trans p.ptr)
  · intro i l
    simp only [after,act,key,ite_eq_right (show i≠51 by omega),ite_eq_right (show i≠3 by omega),e,w,
      ite_eq_right (show i≠52 by omega)]
    exact p.high _ l
  · intro i l
    change z.field i≠0 ↔ _
    by_cases eq : i=j
    · rw [eq];exact h
    · rw [k i eq]
      exact p.data i (by omega)

def publish (t : Table) := seek t (StencilPort.header t) ;;ₚ block openRead ;;ₚ loop (.le 4 3) closeOne

theorem publishRun (sc : Scalars P) (p : Manifest t u d x) (empty : x.result=[])
    (dim : x.index (StencilPort.header t)=64*u.n) (hn : 0<u.n) :
    ∃ y, Runs sc u (publish t) x y (seekFee u.n+(10+(count u*8+1))) ∧ Closing t u x (count u) y := by
  obtain ⟨w,r,f,a⟩ := seekRun t (StencilPort.header t) sc u dim
  obtain ⟨z,k,h⟩ := openReadRun sc p empty f a hn
  have step : ∀ j, j<count u → ∀ y, Closing t u x j y →
      ¬test y (.le 4 3) ∧ ∃ z, Runs sc u closeOne y z 6 ∧ Closing t u x (j+1) z := by
    intro j hj y s
    refine ⟨?_,closeOneRun sc hn s⟩
    rw [test,s.cursor,s.count];omega
  have stop : ∀ y, Closing t u x (count u) y → test y (.le 4 3) := by
    intro y s
    rw [test,s.cursor,s.count];omega
  obtain ⟨y,g,v⟩ := iterate (Closing t u x) h step stop
  exact ⟨y,r.seq (k.seq g),v⟩

end PortChart
