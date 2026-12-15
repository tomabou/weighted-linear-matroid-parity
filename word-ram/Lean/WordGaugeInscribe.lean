import WordGaugeInverse
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

variable {xs : List Nat}
theorem storeRow {c : Nat} {dst l u sg : Expr} {a₁ a₂ a₃ : Nat} (p : At ρ r c t)
    (a : Reader ρ h dst k a₁) (x : Eval h ρ l i a₂) (y : ∀g,Clean h g → ∃ q,Eval g ρ u j q ∧ q≤a₃)
    (e : ∀ g : Mem b,Eval g ρ sg s 1)
    (sk : Small b k) (si : Small b i) (sj : Small b j) (pm : s=1∨s= -1) :
    ∃ h' q,Exec h ρ (triple dst l u sg) h' q ∧ Clean h h' ∧
      Kept h h' k ∧ (∀d<k,get h' .gram 1 d 0=get h .gram 1 d 0) ∧ Op h' k i j s ∧ q≤3*a₁+a₂+a₃+12 := by
  let h₁ := put h .gram 1 k 0 i
  let h₂ := put h₁ .gram 1 k 1 j
  let h₃ := put h₂ .gram 1 k 2 s
  have clean : Clean h h₁ := writing _ _ _ _
  have next : Clean h h₂ := clean.trans (writing _ _ _ _)
  have s₁ : Small b 1 := p.space.down (by decide)
  have s₂ : Small b 2 := p.space.down (by decide)
  have ss : Fits b s := p.fits (by omega)
  have exec₁ : Exec h ρ (.store .gram (.reg .labels) dst .zero l) h₁ (1+a₁+1+a₂+1) :=
    .store (var_read p.one) (a h .refl) zero_read x
  obtain ⟨q,ey,fy⟩ := y h₁ clean
  have exec₂ : Exec h₁ ρ (.store .gram (.reg .labels) dst (.reg .labels) u) h₂ (1+a₁+1+q+1) :=
    .store (var_read p.one) (a h₁ clean) (var_read p.one) ey
  have exec₃ : Exec h₂ ρ (.store .gram (.reg .labels) dst two sg) h₃ (1+a₁+3+1+1) :=
    .store (var_read p.one) (a h₂ next) p.two (e h₂)
  refine ⟨_,_,.both exec₁ (.both exec₂ exec₃),next.trans (writing _ _ _ _),?_,?_,?_,by omega⟩
  · intro d i' j' s' lt op
    have ne : d≠k := by omega
    have untouched (d' : Nat) : get h₃ .gram 1 d d'=get h .gram 1 d d' := by
      simp [get,h₃,h₂,h₁,put,idx_eq op.base,ne]
    exact ⟨op.base,(untouched _).trans op.left,(untouched _).trans op.right,
      (untouched _).trans op.op,op.pm⟩
  · intro d lt
    have sm := sk.down (Nat.le_of_lt lt)
    have ne : d≠k := by omega
    simp [get,h₃,h₂,h₁,put,idx_eq sm,ne]
  refine ⟨sk,?_,?_,written s₁ sk s₂ ss,pm⟩
  · unfold h₃ h₂
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ ss,ite_eq_right (by simp)]
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ (nat_fits sj),ite_eq_right (by simp)]
    exact written s₁ sk small_zero (nat_fits si)
  unfold h₃
  rw [read_put _ _ _ s₁ sk s₁ _ _ _ ss,ite_eq_right (by simp)]
  exact written s₁ sk s₁ (nat_fits sj)


def offsetE := Expr.add (.add (base .tj) (.reg .terms)) (.mul two (.reg .old))
def followE := Expr.add offsetE (.reg .labels)
def pointE := Expr.load .gram (.reg .labels) (fromLink two) .zero
def addrE := Cmd.both (triple offsetE (fromLink two) (fromLink two) (.reg .labels))
  (triple followE pointE offsetE (.reg .scale))

theorem offset {a d : Nat} (p : At ρ r a t) (siz : atReg ρ .terms d)
    (sm : Small b (r+(2*a+d)+2*t)) : Eval h ρ offsetE (r+(2*a+d)+2*t:Nat) 15 := by
  have q:=p.base (h:=h) p.cuts (sm.down (by omega))
  have z := Eval.add q (var_read siz) (by simpa using nat_fits (sm.down (by omega : r+2*a+d≤_)))
  have v:= Eval.mul (h:=h) p.two (var_read p.idx) (by simpa using nat_fits (sm.down (by omega : 2*t≤_)))
  simpa [offsetE,Int.add_assoc] using
    Eval.add z v (by simpa [Int.add_assoc] using nat_fits sm)

def Target (h : Mem b) (w : Books P) (xs : List Nat) (r j : Nat) :=
  Op h (r+steps w xs+2*j) (dir (tip w (key w j))) (dir (tip w (key w j))) 1 ∧
  Op h (r+steps w xs+2*j+1) (get h .gram 1 (dir (tip w (key w j))) 0).toNat
    (r+steps w xs+2*j) (-1)

theorem inscribe (ok : Ready sc u x) (data : Index h x.book (axes x) dir r)
    (rev : Rev h x.book (axes x) r (axes x).length)
    (p : At ρ r x.book.cs.length t) (siz : atReg ρ .terms (axes x).length)
    (sm : Small b (r+steps x.book (axes x)+2*t+1)) (lt : t<x.book.cs.length) :
    ∃ y q,Exec h ρ addrE y q ∧ Clean h y ∧ Kept h y (r+steps x.book (axes x)+2*t) ∧
      (∀d<r,get y .gram 1 d 0=get h .gram 1 d 0) ∧ Target y x.book (axes x) r t ∧ q≤180 := by
  let w:=x.book
  let d:=r+steps w (axes x)+2*t
  let tipI:=tip w (key w t)
  let pt:=dir tipI
  have st:=ok.state.mounted.st
  have dk:=Slice.docket st ok.state.mounted.stock.cab
  have live:tipI∈axes x:=st.escrow.toNetwork.loc.scope _ (key_mem lt) _ (dk.both (key_mem lt)).1
  have low:pt<r:=data.dim _ live
  have smallPt : Small b pt:=sm.down (by omega)
  have smallD : Small b d:=sm.down (by unfold d w;omega)
  have base (g:Mem b) : Eval g ρ offsetE d 15:=offset p siz smallD
  have next (g:Mem b) : Eval g ρ followE (d+1:Nat) 17:=by
    simpa [followE] using Eval.add (base g) (var_read p.one) (by simpa [d,w] using nat_fits sm)
  have pointer (g:Mem b) (cl:Clean h g):Eval g ρ (fromLink two) pt 8:=by
    unfold pt tipI w
    rw [←(cl.data p.space data).tipAt t lt]
    exact .load p.two (var_read p.idx) p.two
  obtain ⟨g,_,one,c1,k1,u1,dbl,b1⟩:=storeRow (sg:=.reg .labels) p (fun g _=>base g)
    (pointer h .refl) (fun g cl=>⟨_,pointer g cl,Nat.le_refl _⟩)
    (fun _=>var_read p.one) smallD smallPt smallPt (.inl rfl)
  have hi:=List.idxOf_lt_length_iff.mpr live
  have atTip:=rev _ hi
  rw [atAxis,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_idxOf hi] at atTip
  have pv : get g .gram 1 pt 0=addr w r ((axes x).idxOf tipI):=
    (u1 _ (by unfold d;omega)).trans atTip
  have saved:Eval g ρ pointE (addr w r ((axes x).idxOf tipI)) 11:=by
    rw [←pv]
    exact .load (var_read p.one) (pointer _ c1) zero_read
  have fit : Small b (addr w r ((axes x).idxOf tipI)):=sm.down (by unfold addr steps w;omega)
  obtain ⟨y,_,two,c2,k2,u2,f,b2⟩:=storeRow (sg:=.reg .scale) p (fun g _=>next g)
    saved (fun g _=>⟨_,base g,Nat.le_refl _⟩) (fun _=>var_read p.neg) sm fit smallD (.inr rfl)
  have keep (i:Nat) (li:i<r):get y .gram 1 i 0=get h .gram 1 i 0:=
    (u2 _ (by omega)).trans (u1 _ (by unfold d;omega))
  refine ⟨y,_,.both one two,c1.trans c2,fun l op=>k2 (by unfold d w at *;omega) (k1 l op),keep,
    ⟨k2 (by unfold d w;omega) dbl,?_⟩,by omega⟩
  rw [keep _ low,atTip,Int.toNat_natCast]
  exact f

#print axioms inscribe
end WordRAM.Native.Low32.Flat.Balanced
