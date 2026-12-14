import PortPackInk
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

def cell := block [.get 12 16] ;;ₚ
  fork (.le 1 12) (block [.lit 13 40]) (Yard.runUp 13 30 12 1)
def advance := block [.save 17 13,.inc 16,.inc 17,.inc 18]
def choose := cell ;;ₚ advance
def addresses := loop (.le 1 18) choose

def fixed (i : Nat) := i<11 ∨ 18<i

structure Changed (x y : Ctrl F P) (U N : Nat) : Prop extends Quiet x y where
  keep : ∀k,fixed k→(k<U ∨ U+N≤k)→y.index k=x.index k

structure Going (x y : Ctrl F P) (U M T N : Nat) (a : Alias) (L : List Nat) (n : Nat) : Prop
    extends Changed x y U N where
  read : y.index 16=T+N+n
  write : y.index 17=U+n
  offset : y.index 18=n
  seen : Routed y U M n a L

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem cellRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (base : x.index 30=M)
    (addr : x.index (x.index 16)=address N a L i)
    (bound : ∀i∈L,i<N) :
    ∃y,Runs sc u cell x y (4*N+6) ∧ Quiet x y ∧
      (∀k,k<11 ∨ 13<k→y.index k=x.index k) ∧ y.index 13=routesTo M a L i := by
  let m:=setI x 12 (address N a L i)
  have r : Runs sc u (block [.get 12 16]) x m 1 := by
    have e:=straight sc u x [.get 12 16]
    simp only [after,act,addr] at e
    exact e
  by_cases h : a.get i∈L
  · have v : m.index 12=a.get i := if_pos h
    have hi:=bound _ h
    have go : ¬test m (.le 1 12) := by
      rw [test,v];change ¬x.index 1≤a.get i
      omega
    obtain ⟨y,q,e⟩:=Yard.runUpRun sc u m 13 30 12 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
    refine ⟨y,(r.seq (Runs.no go q (block [.lit 13 40]))).mono (by omega),
      ⟨e.field,e.val,e.res⟩,?_,?_⟩
    · intro k hk
      rw [e.kept k (by omega) (by omega)];exact set_ne _ _ (by omega)
    rw [e.out,v,routesTo,if_pos h,Nat.mul_one]
    change x.index 30+_=_
    rw [base]
  have v : m.index 12=N := if_neg h
  have go : test m (.le 1 12) := by
    rw [test,v];exact Nat.le_of_eq size
  let y:=setI m 13 40
  refine ⟨y,(r.seq (Runs.yes go (straight sc u m [.lit 13 40])
    (Yard.runUp 13 30 12 1))).mono (by simp only [List.length_cons,List.length_nil];omega),⟨rfl,rfl,rfl⟩,?_,(if_neg h).symm⟩
  intro k hk
  unfold y m;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem chooseRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (base : x.index 30=M)
    (gap : 49≤U) (sep : U+N≤T) (hi : i<N)
    (back : ∀j,j<N→x.index (T+N+j)=address N a L j) (bound : ∀j∈L,j<N)
    (c : Going x y U M T N a L i) :
    ∃z,Runs sc u choose y z (4*N+10) ∧ Going x z U M T N a L (i+1) := by
  have d : y.index 1=N := (c.keep _ (by unfold fixed;omega) (by omega)).trans size
  have e : y.index 30=M := (c.keep _ (by unfold fixed;omega) (by omega)).trans base
  have read : y.index (y.index 16)=address N a L i := by
    rw [c.read,c.keep _ (by unfold fixed;omega) (by omega),back _ hi]
  obtain ⟨m,r,w,k,v⟩:=cellRun sc u d e read bound
  let z:=after sc m [.save 17 13,.inc 16,.inc 17,.inc 18]
  have p : Runs sc u advance m z 4 := straight sc u m _
  have src:=(k 16 (by decide)).trans c.read
  have ptr:=(k 17 (by decide)).trans c.write
  have cnt:=(k 18 (by decide)).trans c.offset
  have same (j : Nat) (q : fixed j) (off : j≠U+i) : z.index j=y.index j := by
    unfold fixed at q
    unfold z;simp only [after,act,ptr];repeat rw [set_ne _ _ (by omega)]
    exact k _ (by omega)
  refine ⟨z,(r.seq p).mono (by omega),⟨⟨c.toQuiet.link ⟨w.field,w.value,w.result⟩,
    fun _ l m=>(same _ l (by omega)).trans (c.keep _ l m)⟩,?_,?_,?_,?_⟩⟩
  · simp [z,after,act,setI,put,ptr,src,show 16≠U+i by omega];omega
  · simp [z,after,act,setI,put,ptr,show 17≠U+i by omega];omega
  · simp [z,after,act,setI,put,ptr,cnt,show 18≠U+i by omega]
  intro j hj
  by_cases l : j=i
  · subst j
    simp [z,after,act,setI,put,ptr,v,show U+i≠16 by omega,show U+i≠17 by omega,show U+i≠18 by omega]
  exact (same _ (by unfold fixed;omega) (by omega)).trans (c.seen _ (by omega))

theorem addressesRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (base : x.index 30=M) (lo : 49≤U) (sep : U+N≤T)
    (start : x.index 16=T+N) (dest : x.index 17=U) (zero : x.index 18=0)
    (back : ∀j,j<N→x.index (T+N+j)=address N a L j) (bound : ∀j∈L,j<N) :
    ∃y,Runs sc u addresses x y (N*(4*N+12)+1) ∧ Going x y U M T N a L N := by
  have dim {y : Ctrl F P} {i : Nat} (c : Going x y U M T N a L i) : y.index 1=N :=
    (c.keep _ (by unfold fixed;decide) (by omega)).trans size
  apply iterate (n:=N) (k:=4*N+10) (d:=.le 1 18) (body:=choose)
    (fun i y=>Going x y U M T N a L i)
  · exact ⟨⟨⟨rfl,rfl,rfl⟩,fun _ _ _=>rfl⟩,start,dest,zero,fun _ hi=>False.elim (by omega)⟩
  · intro i hi y c
    exact ⟨by rw [test,dim c,c.offset];omega,chooseRun sc u size base lo sep hi back bound c⟩
  intro y c
  rw [test,dim c,c.offset];omega

#print axioms addressesRun
end PortGauge.Trim.Pack
