import WordRepackTable
namespace WordRAM.Native.Repack.Strip
open WordGram Ordinary
set_option maxHeartbeats 1200000
variable {b m r w j d t n K : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {flip : Bool} {V : Store} {M : Nat→Int} {J : File b} {x : Reg}
  {f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {σ : State b f} {C : Codec F f} {I : InputROM b f}

def line (c : Bank) (flip : Bool) (x : Reg) : Cmd :=
  .loop .blk (.reg .blocks) (.loop .dig (.reg x) (.store c (.reg .blk)
    (if flip then .reg .dig else .zero) (if flip then .zero else .reg .dig) .zero))

def row (flip : Bool) (t d : Nat) : Zone :=
  fun u i j=>u=t ∧ i=(if flip then d else 0) ∧ j=(if flip then 0 else d)

def stripe (flip : Bool) (r n : Nat) : Zone :=
  upto r fun t=>upto n (row flip t)
def empty : Values := fun _ _ _=>0
def charge (r n : Nat) := 4+r*(4+n*8+3)

theorem clear (br : atReg ρ .blocks r) (len : atReg ρ x n) (nx : x≠.blk)
    (flip : Bool) (c : Bank) (h : Mem b) :
    ∃g,Exec h ρ (line c flip x) g (charge r n) ∧ Done h g c (stripe flip r n) empty := by
  refine paint (h:=h) (fun t=>upto n (row flip t)) br (Same.id h _ (stripe flip r n)) (fun _ _ _ h=>h) ?_
  intro t ht g prior
  refine paint (row flip t) (one_saved len nx) prior (fun _ _ _ k=>⟨t,ht,k⟩) ?_
  intro d hd y _
  let η:=bind (bind ρ .blk t) .dig d
  have st:=br.small.down (Nat.le_of_lt ht)
  have sd:=len.small.down (Nat.le_of_lt hd)
  have rt : atReg η .blk t:=one_saved (one_bound st) (by decide)
  have rd : atReg η .dig d:=one_bound sd
  have i : Eval y η (if flip then .reg .dig else .zero) (if flip then d else 0:Nat) 1:=by
    cases flip
    · exact .zero
    · exact var_read rd
  have j : Eval y η (if flip then .zero else .reg .dig) (if flip then 0 else d:Nat) 1:=by
    cases flip
    · exact var_read rd
    · exact .zero
  refine ⟨_,.store (var_read rt) i j zero_read,?_,?_⟩
  · intro bank u a m su sa sm neg
    rw [read_put _ _ _ su sa sm _ _ _ (nat_fits small_zero),ite_eq_right (by unfold row at neg;grind)]
  rintro _ _ _ su si sj ⟨rfl,rfl,rfl⟩
  exact written su si sj fits_zero

theorem strip (t i j r n : Nat) :
    stripe flip r n t i j ↔ t<r ∧ (if flip then i<n ∧ j=0 else i=0 ∧ j<n) := by
  unfold stripe upto row
  cases flip <;> simp
  grind

theorem others (ok : Done h g c (stripe flip r n) empty) {k : Bank} (ne : k≠c) :
    g k=h k := by
  funext t i j;apply Subtype.ext
  have e:=ok.keep k t i j t.isLt i.isLt j.isLt (.inl ne)
  unfold get at e
  rw [show idx b t.val=t from Fin.ext (idx_eq t.isLt),show idx b i.val=i from Fin.ext (idx_eq i.isLt),
    show idx b j.val=j from Fin.ext (idx_eq j.isLt)] at e
  exact e

def blank {α : Type} [Zero α] (v : Nat→α) (i : Nat) := if i=0 then 0 else v i
def main : Cmd := .store .digit .zero .zero .zero .zero
def aux := Cmd.both (line .digit false .width)
  (.both (line .gram false .labels) (line .gram true .labels))

theorem zeroDot (v : Coord→Int) (ds : List Coord) : dot (fun _=>0) v ds=0 := by
  induction ds <;>simp [dot, *]

theorem reset (tab : TripleTable J V M m r w K) (count : atReg J.env .labels m) :
    ∃E : File b, Exec J.main J.env main E.main 5 ∧
      Exec J.aux J.env aux E.aux (charge r w+(charge r m+charge r m)) ∧
      TripleTable E (blank V) (blank M) m r w K ∧ E.env=J.env ∧ Scope J E := by
  let a:=put J.main .digit 0 0 0 0
  obtain ⟨x,first,dx⟩:=clear tab.br tab.bw (by decide) false .digit J.aux
  obtain ⟨y,second,dy⟩:=clear tab.br count (by decide) false .gram x
  obtain ⟨z,third,dz⟩:=clear tab.br count (by decide) true .gram y
  have digits : z .digit=x .digit := (others dz (by decide : Bank.digit≠.gram)).trans (others dy (by decide))
  refine ⟨⟨a,z,J.env⟩,.store zero_read zero_read zero_read zero_read,
    .both first (.both second third),⟨tab.br,tab.bw,⟨?_,?_⟩,?_,?_,?_⟩,rfl,
    ⟨rfl,rfl,(others dz (by decide : Bank.label≠.gram)).trans
      ((others dy (by decide)).trans (others dx (by decide)))⟩⟩
  · intro t ht i hi d hd
    have st:=tab.br.small.down (Nat.le_of_lt ht)
    have si:=count.small.down (Nat.le_of_lt hi)
    have sd:=tab.bw.small.down (Nat.le_of_lt hd)
    have e : get z .digit t i d=get x .digit t i d:=by unfold get;rw [digits]
    rw [e,blank]
    split
    next eq=>exact dx.data _ _ _ st si sd ((strip _ _ _ _ _).mpr ⟨ht,eq,hd⟩)
    next ne=>
      rw [dx.keep _ _ _ _ st si sd (.inr (by rw [strip];simp [ne]))]
      exact tab.aux.digits t ht i hi d hd
  · intro t ht i hi j hj
    have st:=tab.br.small.down (Nat.le_of_lt ht)
    have si:=count.small.down (Nat.le_of_lt hi)
    have sj:=count.small.down (Nat.le_of_lt hj)
    change get z .gram t i j=_
    rw [gram,blank,blank]
    by_cases right:j=0
    · rw [ite_eq_left right,dot_comm,show (0:Coord→Int)=(fun _=>0) by rfl,zeroDot]
      exact dz.data _ _ _ st si sj ((strip _ _ _ _ _).mpr ⟨ht,hi,right⟩)
    rw [ite_eq_right right,dz.keep _ _ _ _ st si sj (.inr (by rw [strip];simp [right]))]
    by_cases left:i=0
    · rw [ite_eq_left left,show (0:Coord→Int)=(fun _=>0) by rfl,zeroDot]
      exact dy.data _ _ _ st si sj ((strip _ _ _ _ _).mpr ⟨ht,left,hj⟩)
    rw [ite_eq_right left,dy.keep _ _ _ _ st si sj (.inr (by rw [strip];simp [left])),
      dx.keep _ _ _ _ st si sj (.inl (by decide))]
    exact tab.aux.matrix t ht i hi j hj
  · intro i hi
    change get (put J.main .digit 0 0 0 0) .digit 0 i 0=_
    rw [read_put _ _ _ small_zero (count.small.down (Nat.le_of_lt hi)) small_zero _ _ _ fits_zero]
    simp [blank,tab.main i hi]
  · intro i d;unfold blank;split
    · exact Nat.zero_le _
    exact tab.norm _ _
  intro i;unfold blank;split
  · exact Nat.zero_le _
  exact tab.size _


open WordBootAuxCPU (atPC)
def code : List Code := [.execute false main,.execute true aux]
def fee (r w m : Nat) := 7+(charge r w+(charge r m+charge r m))

theorem two (front tail : List Code) (pc : Small b (front.length+1))
    (tab : TripleTable J V M m r w K) (count : atReg J.env .labels m) :
    ∃E,Run C I (front++code++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+2))) (fee r w m) ∧
      TripleTable E (blank V) (blank M) m r w K ∧ E.env=J.env ∧ Scope J E := by
  obtain ⟨⟨a,d,env⟩,emit,grid,tbl,eq,keep⟩:=reset tab count
  change env=J.env at eq
  subst env
  have t0:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=J) (l:=false) (c:=main)
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front code tail 0 (show 0<2 by decide)) emit
  have t1:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=J.save false a) (l:=true) (c:=aux)
    pc (WordBootCell.embedded front code tail 1 (show 1<2 by decide)) grid
  rw [show fee r w m=6+((charge r w+(charge r m+charge r m))+1) by unfold fee;omega]
  exact ⟨_,.more t0 (.one t1),tbl,rfl,keep⟩

#print axioms two
end WordRAM.Native.Repack.Strip
