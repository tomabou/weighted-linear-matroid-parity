import WordGaugeScalarLoadMap
import WordGaugeRelocatedLast
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open Ingest (Same inc)
open Balanced (Extend goal)
open GaugeClass (primarySymbol primary_bound)
def ptr : Expr:=.load .gram (lit 25) (.reg .outer) .zero
def lane : Expr:=.add (lit 16) (.load .gram .zero ptr (.reg .inner))
def shifted : Expr:=.add (.reg .old) (.load .gram (lit 24) ptr .zero)
def emit : Cmd := .both (Ingest.plane 20 0 .seen .width lane)
  (Ingest.plane 21 0 .seen .labels shifted)
def fee (m n : Nat):=Ingest.cost 20 0 m n 91 + Ingest.cost 21 0 m 1 107

def row (h:Mem b) (x:Sheet F P) (r i d:Nat) := get h .gram 0 (handleAt h x r i) d
def tag (h:Mem b) (x:Sheet F P) (r i d:Nat) := (16+row h x r i d).toNat
def amount (h:Mem b) (x:Sheet F P) (r i:Nat):=get h .gram 24 (handleAt h x r i) 0
def price (x:Sheet F P) (i:Nat) := if i<(axes x).length then H x.book i else
  goal x.book (key x.book (i-(axes x).length))

structure Data (sc:Scalars P) (x:Sheet F P) (h:Mem b) (r n K:Nat) : Prop where
  low : ∀i<total x,∀d<n,-16≤row h x r i d ∧ row h x r i d≤15
  val : ∀i<total x,(mainAxis sc).R (price x i) (amount h x r i)
  fit : ∀i<total x,(amount h x r i).natAbs≤K

theorem data (src : Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (cfg:Config ρ x B r n K) (low:Balanced.Source old x n r)
    (hs:heights sc x old B r (axes x).length) (gs:goals sc x old B r x.book.cs.length) :
    Data sc x old r n K := by
  have q (i:Nat) (hi:i<total x) : Val sc old (handleAt old x r i) B (slots x) (price x i) := by
    unfold price handleAt;split
    next l => exact (leaf tape hs ((src.dense i).mpr l)).2.mono (by unfold slots;omega)
    exact gs _ (by unfold total at hi;omega)
  refine ⟨?_,fun i hi=>(q i hi).value,fun i hi=>Nat.le_trans (q i hi).cost cfg.high⟩
  intro i hi d hd
  unfold row handleAt;split
  next l =>
    obtain ⟨p,_,e,b⟩:=low.axis i ((src.dense i).mpr l)
    rw [e,Int.toNat_natCast];exact b d hd
  exact low.cut _ (by unfold total at hi;omega) d hd

def Clear (old y : Mem b) :=
  ∀p, Small b p→p≠20→p≠21→p≠25→∀i d,get y .gram p i d=get old .gram p i d

def grid (h:Mem b) (x:Sheet F P) (r:Nat) (i d:Nat) : Int:=tag h x r i d
def scalar (h:Mem b) (x:Sheet F P) (r K:Nat) (i _d:Nat) : Int:=primarySymbol K (amount h x r i)

theorem emitAt (cfg:Config ρ x B r n K) (dta : Data sc x old r n K) (book : Book old h x r (total x))
    (room : Small b (n+1)) :
    ∃z,Exec h ρ emit z (fee (total x) n) ∧ Clear old z ∧
      GaugeRelocated.Source z (total x) n K (tag old x r) (amount old x r) := by
  have sp:=cfg.space
  have one : Small b (0+1):=sp.down (by decide)
  have body (i d:Nat) (hi:i<total x) :
      let η:=bind (bind ρ .outer i) .inner d
      Const η ∧ atReg η .outer i ∧ atReg η .old K :=
    ⟨⟨one_saved (one_saved cfg.one (by decide) : atReg (bind ρ .outer i) .labels 1) (by decide),
      one_saved (one_saved cfg.neg (by decide) : atReg (bind ρ .outer i) .scale (-1)) (by decide),sp⟩,
      one_saved (one_bound (cfg.rows.small.down (Nat.le_of_lt hi))) (by decide),
      one_saved (one_saved cfg.shift (by decide) : atReg (bind ρ .outer i) .old K) (by decide)⟩
  have sg (i:Nat) (hi:i<total x) (d:Nat) (hd:d<n) :
      Small b (tag old x r i d) := by
    have := dta.low i hi d hd;apply sp.down;unfold tag;omega
  obtain ⟨y,run₁,f₁,a⟩:=Ingest.load (p:=20) (d:=0) (old:=h) (e:=lane) (f:=grid old x r) (t:=91)
    cfg.toConst (by decide) (by decide) cfg.rows cfg.width (by decide) (by simpa using cfg.width.small) (by
      intro i hi d hd g s
      obtain ⟨cn,idx,_⟩:=body i d hi
      have l : get g .gram 25 i 0=handleAt old x r i:=by
        rw [s.gr _ (sp.down (by decide)) _ _ small_zero (by omega),book.ptr _ hi]
      have p : Eval g (bind (bind ρ .outer i) .inner d) ptr (handleAt old x r i) 54:=by
        rw [←l];exact .load (cn.literal 25 (by decide)) (var_read idx) zero_read
      have sd:=cfg.width.small.down (Nat.le_of_lt hd)
      have e : get g .gram 0 (handleAt old x r i) d=row old x r i d:=by
        rw [s.gr _ small_zero _ _ sd (by omega),book.fr.gr _ small_zero _ _ sd (by omega)];rfl
      have v : Eval g (bind (bind ρ .outer i) .inner d) (.load .gram .zero ptr (.reg .inner))
          (row old x r i d) 57:=by
        rw [←e];exact .load zero_read p (var_read (one_bound sd))
      have sz: Fits b (grid old x r i d):=nat_fits (sg i hi d hd)
      refine ⟨?_,sz⟩
      have eq : grid old x r i d = 16+row old x r i d :=by
        have:=dta.low i hi d hd;unfold grid tag;omega
      rw [eq] at sz ⊢
      exact .add (cn.literal 16 (by decide)) v sz)
  obtain ⟨z,run₂,f₂,p⟩:=Ingest.load (p:=21) (d:=0) (old:=y) (e:=shifted) (f:=scalar old x r K) (t:=107)
    cfg.toConst (by decide) (by decide) cfg.rows cfg.one (by decide) one (by
      intro i hi d _ g s
      obtain ⟨cn,idx,k⟩:=body i d hi
      have l : get g .gram 25 i 0=handleAt old x r i:=by
        rw [s.gr _ (sp.down (by decide)) _ _ small_zero (by omega),
          f₁.gr _ (sp.down (by decide)) _ _ small_zero (by omega),book.ptr _ hi]
      have p : Eval g (bind (bind ρ .outer i) .inner d) ptr (handleAt old x r i) 54:=by
        rw [←l];exact .load (cn.literal 25 (by decide)) (var_read idx) zero_read
      have e : get g .gram 24 (handleAt old x r i) 0=amount old x r i:=by
        rw [s.gr _ (sp.down (by decide)) _ _ small_zero (by omega),
          f₁.gr _ (sp.down (by decide)) _ _ small_zero (by omega),
          book.fr.gr _ (sp.down (by decide)) _ _ small_zero (by omega)];rfl
      have v : Eval g (bind (bind ρ .outer i) .inner d) (.load .gram (lit 24) ptr .zero)
          (amount old x r i) 105:=by
        rw [←e];exact .load (cn.literal 24 (by decide)) p zero_read
      have sz: Fits b (scalar old x r K i d):=nat_fits (cfg.room.down (primary_bound (dta.fit i hi)))
      refine ⟨?_,sz⟩
      have eq : scalar old x r K i d = (K:Int)+amount old x r i :=by
        have:=dta.fit i hi;unfold scalar primarySymbol;omega
      rw [eq] at sz ⊢
      exact .add (var_read k) v sz)
  refine ⟨z,.both run₁ run₂,?_,⟨cfg.rows.small,cfg.width.small,sg,?_⟩,room,cfg.room,
    fun i hi=>p i hi 0 (by decide),dta.fit⟩
  · intro p sp l r k i d
    have mod : WordRAM.idx b (WordRAM.idx b d).val=WordRAM.idx b d := Fin.ext (idx_eq (WordRAM.idx b d).isLt)
    unfold get
    rw [←mod]
    have e:=(f₂.gr p sp i _ (WordRAM.idx b d).isLt (.inl r)).trans
      ((f₁.gr p sp i _ (WordRAM.idx b d).isLt (.inl l)).trans
       (book.fr.gr p sp i _ (WordRAM.idx b d).isLt (.inl k)))
    exact e
  intro i hi d hd
  rw [f₂.gr _ (sp.down (by decide)) _ _ (cfg.width.small.down (Nat.le_of_lt hd)) (by omega)]
  simpa only [Nat.zero_add,grid] using a i hi d hd

#print axioms emitAt
end WordRAM.Native.Low32.Flat.Main
