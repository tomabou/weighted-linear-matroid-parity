import WordCPUUnique
import WordLowSchedule
import WordAuditPositions
import WordAuditHistogram
namespace WordRAM.Native.Low32.Flat.Freeze
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

open Reopen Reopen.Gauge
variable {w : Books P} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}

def Saved (old h:Mem b) :=
  ∀p:Nat,Small b p→p≠0→∀i j,get old .gram p i j=get h .gram p i j

theorem Saved.trans {u:Mem b} (a:Saved old h) (c:Saved h u) : Saved old u :=
  fun p sp nz i j=>(a p sp nz i j).trans (c p sp nz i j)

def onlyZero : Cmd→Prop
  | .store a t _ _ _ => a=.gram→t=.zero
  | .both l r=>onlyZero l ∧ onlyZero r
  | .loop _ _ body=>onlyZero body

theorem save {cmd:Cmd} (e:Exec old ρ cmd h n) (z:onlyZero cmd) : Saved old h := by
  induction cmd generalizing old ρ h n with
  | store a t y j f=>
    cases e with
    | store ex _ _ _=>
      intro p sp nz i l
      by_cases same:a=.gram
      · subst a
        change _→t=.zero at z
        specialize z rfl
        subst t
        cases ex
        simp [get,put,idx_eq sp,nz]
      simp [get,put,Ne.symm same]
  | both l r hl hr=>
    cases e with
    | both el er=>exact (hl el z.1).trans (hr er z.2)
  | loop i a c ih=>
    cases e with
    | @loop _ _ _ _ _ k _ q _ count st=>
      clear count
      change onlyZero c at z
      induction k generalizing q h with
      | zero=>cases st;exact fun _ _ _ _ _=>rfl
      | succ k hk=>
        cases st with
        | step prev _ run=>exact (hk prev).trans (ih run z)

theorem Saved.data (q : Saved old h) (s : Small b 66) (p : Index old w xs dir r) :
    Index h w xs dir r := by
  refine ⟨p.dim,?_,?_,?_,?_,?_⟩
  · intro;intro;rw [←q 2 (s.down (by decide)) (by decide)];exact p.lhs _ ‹_›
  · intro;intro;rw [←q 2 (s.down (by decide)) (by decide)];exact p.rhs _ ‹_›
  · intro;intro;rw [←q 2 (s.down (by decide)) (by decide)];exact p.tipAt _ ‹_›
  · intro;intro;rw [←q 3 (s.down (by decide)) (by decide)];exact p.ptr _ ‹_›
  intro;intro;intro;intro;rw [←q 4 (s.down (by decide)) (by decide)];exact p.mask _ ‹_› _ ‹_›

theorem staged (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Regime ρ x.book (axes x) n r) (pre : InputAt sc n x old dir r 0) :
    ∃ h q,Exec old ρ (.both schedule batch) h q ∧ h .digit=old .digit ∧
      InputAt sc n x h dir r 0 ∧ Index h x.book (axes x) dir r ∧
      (∀i∈axes x,physical x r i<r+steps x.book (axes x) ∧
        Has sc h n (physical x r i) (H x.book i)) ∧
      LowBank sc n x.book (buffer h x r) ∧
      q≤12+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+
        (12+14220*(n+1))*steps x.book (axes x) := by
  obtain ⟨h,q,run,stable,init,all,bank,cost⟩:=stored ok data reg pre
  refine ⟨h,q,run,stable,init,?_,all,bank,cost⟩
  cases run with
  | @both _ _ _ _ g _ _ _ a e=>
    have keep:Saved g h:=save e (by simp [onlyZero,batch,row,cycle])
    apply keep.data reg.space
    have unique:=program ok data reg
    obtain ⟨h',_,a',clean,_,_⟩:=unique
    have eq:g=h':=by exact (a.unique a').1
    rw [eq];exact clean.data reg.space data

def headOf (w:Books P) (i:Nat) (xs:List Nat) :=
  xs.find? fun k=>w.sets k i

def refAxis (w:Books P) (i:Nat) := ((headOf w i w.cs).map (tip w)).getD i

def headName (w:Books P) (dir:Nat→Nat) (i:Nat) (xs:List Nat) :=
  ((headOf w i xs).map (fun k=>dir (tip w k))).getD 0

def matchKey : Expr :=
  .test (.reg .hit)
    (.test (.load .gram four (.reg .seen) fromLeaf) .zero
      (.load .gram two (.reg .seen) two)) (.reg .hit)

def firstName : Expr := .fold .seen .hit (.reg .tj) matchKey
def owner : Expr := .test firstName fromLeaf firstName

structure Scene (h:Mem b) (x:Sheet F P) (dir:Nat→Nat) (r:Nat) : Prop where
  data:Index h x.book (axes x) dir r
  inj:∀i∈axes x,∀j∈axes x,dir i=dir j→i=j
  pos:∀i∈axes x,0<dir i
  tips:∀k∈x.book.cs,tip x.book k∈axes x

theorem Scene.ref (q:Scene h x dir r) (mi:i∈axes x) : refAxis x.book i∈axes x:=by
  unfold refAxis headOf
  cases hh:x.book.cs.find? (fun k=>x.book.sets k i) with
  | none=>exact mi
  | some a=>exact q.tips _ (List.mem_of_find?_eq_some hh)

theorem Scene.range (q:Scene h x dir r) (sub:xs⊆x.book.cs)
    (mi:i∈axes x) : headName x.book dir i xs<r := by
  unfold headName headOf
  cases hh:xs.find? (fun k=>x.book.sets k i) with
  | none=>exact Nat.lt_trans (q.pos _ mi) (q.data.dim _ mi)
  | some a=>exact q.data.dim _ (q.tips _ (sub (List.mem_of_find?_eq_some hh)))

theorem reach (q:Scene h x dir r) (p:At ρ r x.book.cs.length t)
    (mt:t<(axes x).length) (k:Nat) (le:k≤x.book.cs.length) :
    ∃ cost,Iter h ρ .seen .hit matchKey k
      (headName x.book dir (atAxis (axes x) t) (x.book.cs.take k)) cost ∧
      cost≤1+34*k := by
  let i:=atAxis (axes x) t
  have mi:i∈axes x:=axis_mem mt
  induction k with
  | zero=>exact ⟨_,.start,by omega⟩
  | succ k ih=>
    obtain ⟨_,prev,cost⟩:=ih (by omega)
    let a:=headName x.book dir i (x.book.cs.take k)
    have sk:Small b k:=p.cuts.small.down (by omega)
    have unit:=p.pass k a
    have idx:atReg (bind2 ρ .seen .hit k a) .seen k:=counter sk (by decide)
    have sa:Small b a:=p.start.small.down (Nat.le_of_lt (q.range (List.take_subset _ _) mi))
    have fit:=nat_fits sa
    have acc:=var_read (h:=h) (accumulator (ρ:=ρ) (i:=.seen) (j:=.hit) (t:=k) fit)
    have ptr:Eval h (bind2 ρ .seen .hit k a) fromLeaf (dir i) 8:=by
      unfold i
      rw [←q.data.ptr _ mt];exact .load unit.three (var_read unit.idx) zero_read
    have see:=Eval.load (a:=.gram) unit.four (var_read idx) ptr
    rw [q.data.mask k le i mi] at see
    have read:Eval h (bind2 ρ .seen .hit k a) (.load .gram two (.reg .seen) two)
        (dir (tip x.book (key x.book k))) 8:=by
      rw [←q.data.tipAt _ le];exact .load unit.two (var_read idx) unit.two
    change Iter _ _ _ _ _ _ (a:Int) _ at prev
    rw [List.take_succ_eq_append_getElem le]
    change ∃ cost,Iter _ _ _ _ _ _ (headName x.book dir i _ :Int) cost ∧ _
    cases hh:headOf x.book i (x.book.cs.take k) with
    | some l=>
      have live:=q.tips l (List.take_subset _ _ (List.mem_of_find?_eq_some hh))
      have positive:0<a:=by simp [a,headName,hh,q.pos _ live]
      have equals:headName x.book dir i (x.book.cs.take k++[x.book.cs[k]])=a:=by
        unfold headOf at hh
        simp only [a,headName,headOf,List.find?_append,hh,Option.some_or]
      rw [equals,Nat.mul_succ]
      exact ⟨_,.step prev sk fit (.no acc (by omega) acc),by omega⟩
    | none=>
      have empty:a=0:=by simp [a,headName,hh]
      have hit:Eval h (bind2 ρ .seen .hit k a) (.reg .hit) 0 1:=by
        exact (show (a:Int)=0 by omega) ▸ acc
      unfold headOf at hh
      have eq:x.book.cs[k]=key x.book k:=by simp [key,List.getElem?_eq_getElem le]
      rw [eq,Nat.mul_succ]
      by_cases active:x.book.sets (key x.book k) i=true
      · rw [ite_eq_left active] at see
        simp only [headName,headOf,List.find?_append,hh,List.find?_cons,active,
          Option.none_or,Option.map_some,Option.getD_some]
        exact ⟨_,.step prev sk fit (.yes hit (.no see (by decide) read)),by omega⟩
      rw [ite_eq_right active] at see
      simp [headName,headOf,List.find?_append,hh,active]
      exact ⟨_,.step prev sk fit (.yes hit (.yes see .zero)),by omega⟩

theorem locate (q:Scene h x dir r) (p:At ρ r x.book.cs.length t)
    (mt:t<(axes x).length) :
    ∃ cost,Eval h ρ owner (dir (refAxis x.book (atAxis (axes x) t))) cost ∧
      cost≤17+68*x.book.cs.length := by
  let i:=atAxis (axes x) t
  obtain ⟨c,loop,le⟩:=reach q p mt _ (Nat.le_refl _)
  rw [List.take_length] at loop
  have result:Eval h ρ firstName (headName x.book dir i x.book.cs) (1+c+2):=
    .fold (var_read p.cuts) loop
  unfold headName at result
  unfold refAxis
  cases hh:headOf x.book i x.book.cs with
  | none=>
    rw [hh] at result
    have ptr:Eval h ρ fromLeaf (dir i) 8:=by
      unfold i;rw [←q.data.ptr _ mt];exact .load p.three (var_read p.idx) zero_read
    exact ⟨_,.yes result ptr,by omega⟩
  | some k=>
    rw [hh] at result
    have positive:=q.pos _ (q.tips k (List.mem_of_find?_eq_some hh))
    change Eval _ _ _ (dir (tip x.book k):Int) _ at result
    exact ⟨_,.no result (by omega) result,by omega⟩

#print axioms locate
#print axioms reach
#print axioms staged
end WordRAM.Native.Low32.Flat.Freeze
