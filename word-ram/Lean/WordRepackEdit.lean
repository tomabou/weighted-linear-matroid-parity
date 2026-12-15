import WordRepackFirst
namespace WordRAM.Native.Repack.Active
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Low32.Ingest (plane Grid)
open WordRelative.Source (Good boot seed)

open PortController (span grand)
open WordOrbit.Packed (previous priorAxis)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {u : Input F P} {sc : Scalars P} {A : Harvest F P} {routes : Nat→List Nat}


variable {s : Nat} {T : TensorBlocks.Table} {L : Nat→Int} {xs : List Nat} {X : ParityPrice.Lex P}


open Stitch (putAt)
open Linear (Rule RoomFor)
variable {es : List (Expr × Expr)} {ys : Terms Nat} {z x d : Int} {v : Coord→Int}

theorem Directory.stay (dir : Directory h S xs m) (eq : g .gram=h .gram) : Directory g S xs m :=
  ⟨dir.zero,dir.addr,fun i hi=>by unfold get; rw [eq]; exact dir.row _ hi,dir.bound⟩

theorem Directory.trim (dir : Directory h S xs m) {ys : List Nat} (le : ys⊆xs) :
    Directory h S ys m :=
  ⟨dir.zero,fun _ hi=>dir.addr _ (le hi),fun _ hi=>dir.row _ (le hi),fun _ hi=>dir.bound _ (le hi)⟩

theorem Directory.push (dir : Directory h S xs m) (size : Small b 66) (si : Small b (i+1)) (sm : Small b m) :
    Directory (put h .gram 13 (i+1) 0 m) (putAt S i m) (i::xs) (m+1) := by
  have s13 := size.down (show 13≤66 by decide)
  have s0 := size.down (show 0≤66 by decide)
  have addr (j : Nat) (hj : j∈i::xs) : Small b (j+1) := by
    rcases List.mem_cons.mp hj with rfl|hj
    · exact si
    · exact dir.addr j hj
  refine ⟨by omega,addr,?_,?_⟩
  · intro j hj
    rw [read_put _ _ _ s13 (addr j hj) s0 _ _ _ (nat_fits sm)]
    by_cases eq : j=i
    · simp [eq,putAt]
    have k := dir.row j ((List.mem_cons.mp hj).resolve_left eq)
    simp [putAt,eq,k]
  intro j hj
  by_cases eq : j=i
  · simp [putAt,eq]
  have k := dir.bound _ ((List.mem_cons.mp hj).resolve_left eq)
  rw [putAt,ite_eq_right eq];omega

def stamp : Cmd := .store .gram (lit 13) (.reg .old) .zero (.reg .hit)
def post : List Code :=
  [.lit .labels 1,.lit .scale (-1),.execute false stamp,
    .compute false .hit (.add (.reg .hit) (.reg .labels))]

structure ActiveAt (H : File b) (i m : Nat) : Prop where
  src : atReg H.env .old (i+1:Nat)
  dst : atReg H.env .hit m
  blk : atReg H.env .blk 0
  dig : atReg H.env .dig 0

structure Published (H : File b) (i m : Nat) : Prop extends ActiveAt H i m where
  fixed : Low32.Const H.env

theorem publish (front tail : List Code) (pc : Small b (front.length+3))
    (tab : TripleTable H V M (m+1) r w K) (dir : Directory H.main S xs m)
    (a : ActiveAt H i m) (size : Small b 66) (room : Small b (m+1)) :
    ∃D,Run C I (front++post++tail) (atPC σ H front.length) (.step (atPC σ D (front.length+4))) 39 ∧
      TripleTable D V M (m+1) r w K ∧ Published D i (m+1) ∧
      Directory D.main (putAt S i m) (i::xs) (m+1) ∧
      Low32.Ingest.Same H.main D.main 13 0 1 := by
  let A := save H .labels 1
  let B := save A .scale (-1)
  let U := B.save false (put H.main .gram 13 (i+1) 0 m)
  let D := save U .hit (m+1:Nat)
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front post tail j hj
  have ok (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  have f1 : Fits b 1 := size.down (by decide)
  have f2 : Fits b (-1) := size.down (by decide)
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (ok 1 (by decide)) (ent 1 (by decide)) f2
  have cin : Low32.Const B.env := ⟨decode f1,decode f2,size⟩
  have emit : Exec B.main B.env stamp U.main 31 :=
    .store (cin.literal _ (by decide)) (var_read (show atReg B.env .old (i+1:Nat) from a.src))
      zero_read (var_read (show atReg B.env .hit m from a.dst))
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=stamp)
    (ok 2 (by decide)) (ent 2 (by decide)) emit
  have inc : Eval U.main U.env (.add (.reg .hit) (.reg .labels)) (m+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg B.env .hit m from a.dst)) (var_read cin.one) (room.down (by omega))
  have t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.hit)
    pc (ent 3 (by decide)) inc (nat_fits room)
  have s : Low32.Ingest.Same H.main D.main 13 0 1 :=
    Low32.Ingest.Same.add (j:=i+1) (i:=0) .id (by decide) m
  refine ⟨D,.more t0 (.more t1 (.more t2 (.one t3))),
    ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨a.src,ownEnv U .hit (nat_fits room),a.blk,a.dig⟩,⟨cin.one,cin.neg,size⟩⟩,
    dir.push size a.src.small a.dst.small,s⟩
  intro j hj;unfold get;rw [s.other _ (by decide)];exact tab.main _ hj

def edit (es : List (Expr × Expr)) (x d : Int) := Dynamic.text es x d++post

theorem mutate (front tail : List Code) (pc : Small b (front.length+4*es.length+10))
    (tab : TripleTable H V M m r w K) (dir : Directory H.main S xs m)
    (p : Published H i m) (rule : Rule V M m K a ys x d z v)
    (room : RoomFor b ys.length a K w x d) (small : Small b (m+1)) (lim : ys.length≤7)
    (feed : Dynamic.Feed H es ys) :
    ∃D q,Run C I (front++edit es x d++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+4*es.length+11))) q ∧ q≤2140+Dynamic.fee r w m ys.length ∧
      TripleTable D (putAt V m v) (putAt M m z) (m+1) r w K ∧ Published D i (m+1) ∧
      Directory D.main (putAt S i m) (i::xs) (m+1) ∧
      ∀p,Small b p → p≠13 → ∀j k,get D.main .gram p j k=get H.main .gram p j k := by
  obtain ⟨A,q,t0,le,tab',eq,_,env⟩ := Dynamic.update (C:=C) (I:=I) (σ:=σ) front (post++tail)
    (pc.down (by omega)) tab rule room p.dst p.blk p.dig p.fixed lim feed
  have pos : ActiveAt A i m :=
    ⟨(env .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.src,
    (env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dst,
    (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blk,
    (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dig⟩
  have len : (Dynamic.text es x d).length=4*es.length+7 := by
    unfold Dynamic.text;rw [List.length_append,Dynamic.len]
    have : (Dynamic.call es.length x d).length=6 := rfl
    omega
  obtain ⟨D,t1,b,e,h,g⟩ := publish (C:=C) (I:=I) (σ:=σ) (front++Dynamic.text es x d) tail
    (pc.down (by rw [List.length_append,len];omega)) tab' (dir.stay eq) pos p.fixed.space small
  rw [List.length_append] at t1
  simp only [edit,List.append_assoc] at t0 t1 ⊢
  rw [show front.length+4*es.length+11=front.length+(Dynamic.text es x d).length+4 by omega]
  refine ⟨D,_,t0.append t1,by omega,b,e,h,?_⟩
  intro u su ne j k
  rw [frame g u su ne j k];unfold get;rw [eq]

#print axioms mutate
end WordRAM.Native.Repack.Active
