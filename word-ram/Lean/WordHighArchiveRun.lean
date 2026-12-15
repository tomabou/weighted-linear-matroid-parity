import WordHighArchive
import WordHighStartup
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

open WordRoll.Buckets (ReadyAt Core expression walk nextReg)
open WordBootAuxCPU (jumpAt)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {J:File b} {v:Coord→Int} {args:Terms Nat} {dest:Nat}

open WordOrbit.Raw (LowBank Stable atMark fixedMask stalkUnique)
open WordOrbit.Raw.Affine (oldTip oldTip_exact commonRow small interior boss)
open WordClockMin (role hgt)
open WordAudit.Anchor (extract_center)
variable {buf : Nat→Nat→Int} {α β γ : Nat→Int} {initial : Sheet F P}
  {V' : Store} {M' : Nat→Int} {d : Nat}

open WordOrbit.Packed (Dense)
open PortController (span)
open Low32.Flat (Index key)
variable {h g y:Mem b} {ρ:Env b}


open Classical in
structure Archived (h:Mem b) (x:Sheet F P) (base N:Nat):Prop where
  anchor:get h .gram 13 0 3=base
  whereAt:∀d,d+1<N→get h .gram 13 (d+1) 4 =
    if ∃k∈x.book.cs,x.book.stalk k=d then (receipt base x d:Int) else 0

def Partial (h:Mem b) (x:Sheet F P) (base N t:Nat):Prop :=
  ∀d,d+1<N→(get h .gram 13 (d+1) 4=0 ∧ ∀j<t,x.book.stalk j≠d) ∨
    (get h .gram 13 (d+1) 4=receipt base x d ∧ ∃j<t,x.book.stalk j=d)

theorem cleanAt (h:Mem b) (cfg:Counters ρ start k t N) (init:get h .gram 13 0 3=base):
    ∃g q,Steps h ρ .old clear N g q ∧ q≤1+42*N ∧ Frame h g ∧
      get g .gram 13 0 3=base ∧ ∀j<N,get g .gram 13 j 4=0:=by
  suffices ∀n≤N,∃g q,Steps h ρ .old clear n g q ∧ q≤1+42*n ∧ Frame h g ∧
      get g .gram 13 0 3=base ∧ ∀j<n,get g .gram 13 j 4=0 from this N (Nat.le_refl _)
  intro n le
  induction n with
  | zero=>exact ⟨h,_,.start,by omega,Frame.refl _,init,fun _ hj=>by omega⟩
  | succ n ih=>
    obtain ⟨g,q,e,bnd,f,a,s⟩:=ih (by omega)
    have sm:=cfg.space
    have sn:Small b n:=cfg.bound.small.down (by omega)
    have old:atReg (bind ρ .old n) .old n:=by simp [atReg,bind,decode (nat_fits sn)]
    have r:Exec g (bind ρ .old n) clear (pointed g n 4 0) 39:=
      .store ((cfg.lift n).toConst.literal 13 (by decide)) (var_read old)
        ((cfg.lift n).toConst.literal 4 (by decide)) zero_read
    refine ⟨_,_,.step e sn r,by omega,f.trans (edit _ _ _ _ (.inl rfl)),?_,?_⟩
    · simpa [get,pointed,put,idx_eq (sm.down (show 3≤66 by decide))] using a
    intro j hj
    have sj:=cfg.bound.small.down (show j≤N by omega)
    simp [get,pointed,put,idx_eq (sm.down (show 13≤66 by decide)),idx_eq sj,
      idx_eq (sm.down (show 4≤66 by decide))]
    split
    · exact decode (show Fits b 0 from nat_fits small_zero)
    apply s j;omega

theorem runArchive (h:Mem b) (rd:Ready sc u x) (idx:Index h x.book (axes x) dir N)
    (dense:Dense (span u) x.book)
    (cfg:Counters ρ start x.book.cs.length (axes x).length N) (room:Small b (2*N)):
    ∃g q,Exec h ρ archive g q ∧ q≤57+42*N+92*x.book.cs.length ∧ Frame h g ∧
      Archived g x (start+x.book.cs.length) N:=by
  let base:=start+x.book.cs.length
  let b₀:=pointed h 0 3 base
  have sm:=cfg.space
  have sm₀:=sm.down (show 0≤66 by decide)
  have sm₃:=sm.down (show 3≤66 by decide)
  have sm₄:=sm.down (show 4≤66 by decide)
  have sm₁:=sm.down (show 13≤66 by decide)
  have sa:Small b base:=cfg.stop.small.down (by unfold base;omega)
  have ex:Exec h ρ (.store .gram (lit 13) .zero (lit 3) baseExpr) b₀ 41:=
    .store (cfg.toConst.literal 13 (by decide)) zero_read (cfg.toConst.literal 3 (by decide)) cfg.baseRead
  have bs:get b₀ .gram 13 0 3=base:=by
    simp [b₀,get,pointed,put,idx_eq sm₀,idx_eq sm₃,idx_eq sm₁,decode (nat_fits sa)]
  obtain ⟨g,q,e,bd,f,a,s⟩:=cleanAt b₀ cfg bs
  have sf:Frame h g:=(edit h 0 3 base (.inr ⟨rfl,rfl⟩)).trans f
  have stamps (n:Nat) (le:n≤x.book.cs.length):
      ∃y p,Steps g ρ .old stamp n y p ∧ p≤1+92*n ∧ Frame h y ∧
        get y .gram 13 0 3=base ∧ Partial y x base N n:=by
    induction n with
    | zero=>exact ⟨g,_,.start,by omega,sf,a,fun _ u=>.inl ⟨s _ u,by omega⟩⟩
    | succ n ih=>
      obtain ⟨y,p,v,bd',sf',a',s'⟩:=ih (by omega)
      have sn:Small b n:=cfg.stop.small.down (by omega)
      have old:atReg (bind ρ .old n) .old n:=by simp [atReg,bind,decode (nat_fits sn)]
      have nn:n<x.book.cs.length:=le
      have ek:Low32.Flat.key x.book n=n:=by
        unfold Low32.Flat.key
        rw [dense.1,List.getElem?_eq_getElem (by simpa),List.getElem_range];rfl
      have mn:n∈x.book.cs:=by rw [dense.1,List.mem_range];exact nn
      have t:=stampAt rd (sf'.index idx sm) dense (cfg.lift n) old nn room
      unfold writeSlot at t
      rw [ek] at t
      refine ⟨_,_,.step v sn t,by omega,sf'.trans (edit _ _ _ _ (.inl rfl)),?_,?_⟩
      · simpa [get,pointed,put,idx_eq sm₃] using a'
      intro d u
      have sd:Small b (d+1):=cfg.bound.small.down (by omega)
      by_cases eq:x.book.stalk n=d
      · right
        refine ⟨?_,n,by omega,eq⟩
        have eu:bud x.book n=d:=eq
        obtain ⟨left,right⟩:=rd.state.mounted.st.escrow.axes mn
        have tv:tip x.book n∈axes x:=by unfold tip;split;exact left;exact right
        have st:=WordOrbit.Packed.bound dense rd tv
        have sb:Small b (base+tip x.book n):=cfg.stop.small.down (by unfold base;omega)
        simp [receipt,oldTip_exact rd mn eq,get,pointed,put,idx_eq sm₁,idx_eq sd,
          idx_eq sm₄,eu,dir,base]
        simpa [base] using decode (nat_fits sb)
      have ne:bud x.book n≠d:=eq
      have same:get (pointed y (dir (bud x.book n)) 4 (base+tip x.book n)) .gram 13 (d+1) 4=
          get y .gram 13 (d+1) 4:=by
        simp [get,pointed,put,idx_eq sd,dir,Ne.symm ne]
      rw [same]
      rcases s' d u with ⟨e₀,n₀⟩|⟨e₁,j,lj,ej⟩
      · exact .inl ⟨e₀,fun j hj=>by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl;exact n₀ j lt;exact eq⟩
      exact .inr ⟨e₁,j,by omega,ej⟩
  obtain ⟨y,p,v,by',sy,ay,py⟩:=stamps _ (Nat.le_refl _)
  refine ⟨_,_,.both ex (.both (.loop (var_read cfg.bound) e) (.loop cfg.cuts v)),by omega,sy,ay,?_⟩
  intro d hd
  rcases py d hd with ⟨e₀,n₀⟩|⟨e₁,j,lj,ej⟩
  · rw [ite_eq_right];exact e₀
    rintro ⟨j,mj,ej⟩;rw [dense.1,List.mem_range] at mj;exact n₀ j mj ej
  rw [ite_eq_left];exact e₁
  exact ⟨j,by rw [dense.1,List.mem_range];exact lj,ej⟩


theorem slotAt (rd:Ready sc u x) (idx:Index D.main x.book (axes x) dir N)
    (dense:Dense (span u) x.book)
    (tb:TripleTable D V M (start+x.book.cs.length+(axes x).length) r w K)
    (cfg:Control D (start+x.book.cs.length+(axes x).length) start N (axes x).length (axes x).length)
    (room:Small b (2*N)) (pc:Small b p)
    (entry:prog.getD p (.ordinary .abort)=.execute false archive):
    ∃E q,Run C I prog (atPC σ D p) (.step (atPC σ E (p+1))) q ∧
      q≤58+42*N+92*x.book.cs.length ∧ Frame D.main E.main ∧
      Archived E.main x (start+x.book.cs.length) N ∧
      TripleTable E V M (start+x.book.cs.length+(axes x).length) r w K ∧ 
      Control E (start+x.book.cs.length+(axes x).length) start N (axes x).length (axes x).length ∧
      E.aux=D.aux ∧ E.env=D.env:=by
  have ag:Counters D.env start x.book.cs.length (axes x).length N:=
    ⟨cfg.const,cfg.beginAt,cfg.dst,cfg.count,cfg.top⟩
  obtain ⟨g,q,e,d,f,a⟩:=runArchive _ rd idx dense ag room
  have s:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=D) (l:=false) (c:=archive) pc entry e
  refine ⟨_,_,.one s,by omega,f,a,⟨tb.br,tb.bw,tb.aux,?_,tb.norm,tb.size⟩,
    ⟨⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig,cfg.count,cfg.top⟩,cfg.const⟩,cfg.beginAt⟩,rfl,rfl⟩
  intro i hi
  change get g .digit 0 i 0=M i
  unfold get
  rw [f.other .digit (by decide)]
  exact tb.main i hi

#print axioms runArchive
#print axioms slotAt
end WordRAM.Native.Centers
