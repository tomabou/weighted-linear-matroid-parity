import PortSeatOrigin
/-! Boot both card passes from the archived rank, control words and stable arena address. -/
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
open ParityPriceDigits (count)
open PortGauge.Reroll (seek seekRun control controlFloor)

def offset := ((hop 15 17 4 ;;ₚ hop 15 18 4) ;;ₚ hop 16 17 1) ;;ₚ hop 16 18 1

theorem offsetRun (sc : Scalars P)
    (b : Ruler u R x (bank u.n R) (owner (mark u.n R) (physical u.n) 0) (tagsAt u.n R))
    (small : count u ≤ physical u.n) (rank : u.m≤u.n) :
    ∃y,Runs sc u offset x y (22*physical u.n+8) ∧ Untouched x y 11 16 ∧
      Ruler u R y (bank u.n R) (owner (mark u.n R) (physical u.n) (grand u))
        (tagsAt u.n R+grand u) := by
  let a:=jumped x 15 4 (count u)
  let z:=jumped a 15 4 u.m
  let v:=jumped z 16 1 (count u)
  let y:=jumped v 16 1 u.m
  have p:=hopRun sc u x 15 17 4 (by decide) (by decide) (by decide)
  have q:=hopRun sc u a 15 18 4 (by decide) (by decide) (by decide)
  have k:=hopRun sc u z 16 17 1 (by decide) (by decide) (by decide)
  have l:=hopRun sc u v 16 18 1 (by decide) (by decide) (by decide)
  rw [b.pairs] at p
  rw [show a.index 18=u.m from b.rank] at q
  rw [show z.index 17=count u from b.pairs] at k
  rw [show v.index 18=u.m from b.rank] at l
  refine ⟨y,(((p.seq q).seq k).seq l).mono ?_,⟨?_,rfl,rfl,rfl⟩,
    b.dim,b.start,b.words,?_,?_,b.pairs,b.rank⟩
  · have : u.m ≤ physical u.n := by unfold physical;omega
    omega
  · intro i r;unfold y v z a jumped;repeat rw [set_ne _ _ (by omega)]
  · change x.index 15+count u*4+u.m*4=_
    rw [b.lead];unfold owner grand;omega
  change x.index 16+count u*1+u.m*1=_
  rw [b.tag];unfold grand;omega

def ends (t : Table) :=
  ((seek t ;;ₚ takeWord 1 12) ;;ₚ takeWord 1 19) ;;ₚ block [.mov 10 19]

theorem endsRun (sc : Scalars P)
    (b : Ruler u R x (bank u.n R) (owner (mark u.n R) (physical u.n) (grand u))
      (tagsAt u.n R+grand u))
    (s : x.index (control t u.n+1)=E) (o : x.index (control t u.n+2)=B) :
    ∃y,Runs sc u (ends t) x y (47*physical u.n+8) ∧ Untouched x y 10 35 ∧ Control u R B E y := by
  have low:=controlFloor t u.n
  obtain ⟨v,p,m,w,k⟩:=seekRun sc t u b.dim
  obtain ⟨a,q,n,r,stop,sa⟩:=takeWordRun sc u 12 1 (by decide) w low
  obtain ⟨z,g,i,_,here,sb⟩:=takeWordRun sc u 19 1 (by decide) r (by omega)
  let y:=setI z 10 (z.index 19)
  have f : Runs sc u (block [.mov 10 19]) z y 1:=straight sc u _ _
  have free (i : Nat) (l : i<10 ∨ 13≤i ∧ i≤16 ∨ 35<i) : y.index i=x.index i := by
    unfold y
    rw [set_ne _ _ (by omega),sb _ (by omega) (by omega),
      sa _ (by omega) (by omega),k _ (by omega) (by omega)]
  refine ⟨y,(((p.seq q).seq g).seq f).mono (by unfold PortGauge.Reroll.seekFee;omega),
    ⟨fun j l=>free j (by omega),i.field.trans (n.field.trans m.field),
      i.val.trans (n.val.trans m.val),i.res.trans (n.res.trans m.res)⟩,
    (free _ (by decide)).trans b.dim,?_,?_,
    (free _ (by decide)).trans b.start,(free _ (by decide)).trans b.words,
    (free _ (by decide)).trans b.lead,(free _ (by decide)).trans b.tag⟩
  · change z.index 19=B
    rw [here,n.same _ (by omega),m.same _ (by omega)]
    exact o
  change z.index 12=E
  rw [sb _ (by decide) (by decide),stop,m.same _ (by omega),s]

def setup (t : Table) := ((ruler t ;;ₚ setBases) ;;ₚ offset) ;;ₚ ends t

theorem setupRun (sc : Scalars P) (h : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n)
    (s : x.index (control t u.n+1)=E) (o : x.index (control t u.n+2)=B) :
    ∃y,Runs sc u (setup t) x y (551*physical u.n+102) ∧ Untouched x y 10 35 ∧ Control u R B E y := by
  obtain ⟨a,p,k,g⟩:=rulerRun sc h ar dim
  obtain ⟨b,q,l,c⟩:=basesRun sc g
  obtain ⟨v,j,m,d⟩:=offsetRun sc c h.small h.legal.2
  have keep : Untouched x v 10 35:=
    ⟨fun i l₁=>(m.same _ (by omega)).trans ((l.same _ (by omega)).trans (k.same _ l₁)),
      m.field.trans (l.field.trans k.field),m.val.trans (l.val.trans k.val),m.res.trans (l.res.trans k.res)⟩
  have low:=controlFloor t u.n
  obtain ⟨y,f,r,e⟩:=endsRun sc d ((keep.same _ (by omega)).trans s) ((keep.same _ (by omega)).trans o)
  exact ⟨y,(((p.seq q).seq j).seq f).mono (by omega),⟨fun i l₁=>(r.same _ l₁).trans (keep.same _ l₁),r.field.trans keep.field,r.val.trans keep.val,r.res.trans keep.res⟩,e⟩
#print axioms offsetRun
#print axioms endsRun
#print axioms setupRun

end PortSeat
