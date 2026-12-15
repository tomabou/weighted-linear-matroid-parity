import WordRosterPrevious
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

namespace Previous

open Gather (desc)
open Consult.Roster (Slot)
variable {m₀ : Nat}

def indexOf := Expr.load .gram (lit 5) (.add (.reg .inner) (.reg .labels)) (lit 8)
def active := Expr.load .gram (lit 13) (.add indexOf (.reg .labels)) .zero
def target := Expr.add (.mul (lit 8) (.reg .ti)) (.reg .inner)
def again := Expr.add (.reg .inner) (.mul (.reg .scale) (.reg .tj))
def inc := Expr.add (.reg .inner) (.reg .labels)

def listAt (pc : Nat) : List Code := [
  .branch again (.reg .labels) (pc+2),.ordinary (.jump (pc+17)),
  .compute false .old active,.compute false .outer target,.compute false .terms (.reg .ti)]++
  Gather.code (pc+5)++[.compute false .inner inc,.ordinary (.jump pc)]

theorem lineLength (pc : Nat) : (listAt pc).length=17:=rfl

structure Header (ρ : Env b) (n l m R w j : Nat) : Prop extends Const ρ where
  g : atReg ρ .ti n
  total : atReg ρ .tj l
  rank : atReg ρ .hit m
  br : atReg ρ .blocks R
  bw : atReg ρ .width w
  pos : atReg ρ .inner j
  room : Small b (8*n+l+1)
  active : l≤6*n

structure Pool (h : Mem b) (L : List Nat) (u : Input F P) (D : Nat→Nat) : Prop where
  keys : Tape h 8 L
  map : ∀i∈L,get h .gram 13 (i+1) 0=D i
  cap : ∀i∈L,Small b (i+1)

theorem Pool.keep (a : Pool old xs u D₀) (z : Write.Stable old h) (s : Small b 66) :
    Pool h xs u D₀ :=
  ⟨⟨(z.plane 5 (s.down (by decide)) (by decide) _ _).trans a.keys.count,
    fun _ mj=>(z.plane 5 (s.down (by decide)) (by decide) _ _).trans (a.keys.data _ mj)⟩,
    fun _ mi=>(z.plane 13 (s.down (by decide)) (by decide) _ _).trans (a.map _ mi),a.cap⟩

theorem position (a : Const ρ) (b₀ : atReg ρ .inner j) (v : Tape h 8 xs)
    (room : Small b xs.length) (mj : j<xs.length) : Eval h ρ indexOf (atAxis xs j) 32 := by
  rw [←v.data _ mj]
  refine .load (q:=3) (a.literal 5 (by decide)) ?_ (a.literal 8 (by decide))
  rw [Int.natCast_add]
  exact .add (var_read b₀) (var_read (show atReg ρ .labels (1:Nat) from a.one))
    (by rw [←Int.natCast_add];exact nat_fits (room.down mj))

theorem lookupAt (a : Header ρ (grand u) xs.length u.m R width j)
    (v : Pool h xs u D₀) (mj : j<xs.length) : Eval h ρ active (D₀ (atAxis xs j)) 63 := by
  rw [←v.map _ (Flat.axis_mem mj)]
  refine .load (q:=34) (a.literal 13 (by decide)) ?_ zero_read
  rw [Int.natCast_add]
  exact .add (position a.toConst a.pos v.keys a.total.small mj)
    (var_read (show atReg ρ .labels (1:Nat) from a.one))
    (by rw [←Int.natCast_add];exact nat_fits (v.cap _ (Flat.axis_mem mj)))

theorem targetAt (a : Header ρ n l m R width j) (lt : j<l) :
    Eval h ρ target (8*n+j:Nat) 21 := by
  rw [Int.natCast_add,Int.natCast_mul]
  exact .add (.mul (a.literal 8 (by decide)) (var_read a.g) (a.room.down (by omega)))
    (var_read a.pos) (a.room.down (by omega))

def Placed (prog : List Code) (pc : Nat) :=
  ∀i<17,prog.getD (pc+i) (.ordinary .abort)=(listAt pc).getD i (.ordinary .abort)

theorem layout (p : Placed prog pc) : Gather.Placed prog (pc+5) := by
  intro i mi
  rw [Nat.add_assoc,p _ (by omega)]
  change (([Code.branch again (.reg .labels) (pc+2),.ordinary (.jump (pc+17)),
    .compute false .old active,.compute false .outer target,.compute false .terms (.reg .ti)]++
    Gather.code (pc+5)++[.compute false .inner inc,.ordinary (.jump pc)]) : List Code).getD _ _=_
  exact WordBootCell.embedded _ _ _ i mi

theorem branch (p : Placed prog pc) (s : Small b (pc+16)) (a : Header file.env n l m R width j)
    (le : j≤l) : Tick C I prog (atPC σ file pc)
      (.step (atPC σ file (if j=l then pc+1 else pc+2))) 10 := by
  have step : Eval file.main file.env again ((j:Int)+ -1*(l:Int)) 5:=
    .add (var_read a.pos) (.mul (var_read a.neg) (var_read a.total) (a.room.down (by omega)))
      (a.room.down (by omega))
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) file (prog.getD (idx b pc).val _) _ _
  have start:=p 0 (by decide)
  rw [Nat.add_zero] at start
  rw [idx_eq (s.down (show pc≤pc+16 by omega)),start]
  have op:=Do.branch (C:=C) (I:=I) (σ:=go σ pc) (H:=file) (target:=pc+2) step (var_read a.one)
  simp only [Native.chosen,next,go,idx_eq (s.down (show pc≤pc+16 by omega))] at op
  split
  next eq=>rw [ite_eq_right (by omega)] at op;exact op
  next ne=>rw [ite_eq_left (by omega)] at op;exact op

#print axioms lookupAt
#print axioms branch

theorem one (p : Placed prog pc) (s : Small b (pc+16))
    (a : Header file.env (grand u) (axes x).length u.m R width j)
    (mj : j<(axes x).length)
    (q : Pool file.main (axes x) u D₀)
    (tab : WordRAM.Table file.aux V m₀ R width)
    (slots : ∀i∈axes x,Slot sc M V (desc width (grand u)) m₀ (D₀ i) (x.book.p i) (L₀ i))
    (raw : WordRoll.Raw sc u x.harvest L₀) (cap : grand u≤R*width) (pos : 0<width) :
    ∃g, Run C I prog (atPC σ file pc) (.step (atPC σ g pc)) (121+48*grand u) ∧
      Frame file.main g.main (grand u) (8*grand u+j) ∧ Write.Stable file.main g.main ∧ g.aux=file.aux ∧
      Header g.env (grand u) (axes x).length u.m R width (j+1) ∧
      Has sc g.main (grand u) (8*grand u+j) (x.book.p (atAxis (axes x) j)) := by
  let i:=atAxis (axes x) j
  have mi : i∈axes x:=Flat.axis_mem mj
  have slot:=slots _ mi
  have v : Gather.Row file.aux (D₀ i) R width (grand u) (L₀ i):=by
    refine ⟨cap,fun l lt=>by have:=raw.bounded i mi l lt;omega,?_⟩
    intro r₁ mr k mk eq
    rw [tab.digits _ mr _ slot.live _ mk,slot.dig]
    simp [desc,eq]
  have t₀:=branch (C:=C) (I:=I) (σ:=σ) p s a (Nat.le_of_lt mj)
  rw [ite_eq_right (Nat.ne_of_lt mj)] at t₀
  have addr : Small b (D₀ i):=Seed.fits_get (q.map _ mi)
  have ent (i : Nat) (l : i≤16):=s.down (show pc+i≤pc+16 by omega)
  let A:=save file .old (D₀ i)
  let B:=save A .outer (8*grand u+j:Nat)
  let D:=save B .terms (grand u)
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (pr:=prog) (r:=.old)
    (ent 2 (by decide)) (p 2 (by decide)) (lookupAt a q mj) (nat_fits addr)
  have b₀ : Header A.env (grand u) (axes x).length u.m R width j:=
    ⟨⟨a.one,a.neg,a.space⟩,a.g,a.total,a.rank,a.br,a.bw,a.pos,a.room,a.active⟩
  have whereAt:=a.room.down (show 8*grand u+j≤8*grand u+(axes x).length+1 by omega)
  have t₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (pr:=prog) (r:=.outer)
    (ent 3 (by decide)) (p 3 (by decide)) (targetAt b₀ mj) (nat_fits whereAt)
  have t₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (pr:=prog) (r:=.terms)
    (ent 4 (by decide)) (p 4 (by decide)) (var_read (show atReg B.env .ti (grand u) from a.g)) a.g.fit
  have st : Gather.Setup D.env (D₀ i) (8*grand u+j) R width :=
    ⟨⟨a.one,a.neg,a.space⟩,ownEnv file .old (nat_fits addr),ownEnv A .outer (nat_fits whereAt),a.br,a.bw⟩
  obtain ⟨E,moved,keep,stable,aux,ti,hh,ii,jj,post,has⟩:=Gather.copy (C:=C) (I:=I) (σ:=σ) (file:=D)
    (layout p) (s.down (by omega)) (a.room.down (by omega)) pos st (ownEnv B .terms a.g.fit)
    v (raw.tag _ mi)
  have reg : atReg E.env .inner j:=by unfold atReg;rw [ii];exact a.pos
  have sj:=a.total.small.down (show j+1≤(axes x).length from mj)
  have incAt : Eval E.main E.env inc (j+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read reg) (var_read (show atReg E.env .labels (1:Nat) from post.one))
      (by rw [←Int.natCast_add];exact nat_fits sj)
  let F:=save E .inner (j+1:Nat)
  have t₅:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (pr:=prog) (r:=.inner)
    (ent 15 (by decide)) (p 15 (by decide)) incAt (nat_fits sj)
  have last:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:=F) (pr:=prog)
    (dest:=pc) s (p 16 (by decide))
  have g : atReg E.env .ti (grand u):=by unfold atReg;rw [ti];exact a.g
  have t : atReg E.env .tj (axes x).length:=by unfold atReg;rw [jj];exact a.total
  have h : atReg E.env .hit u.m:=by unfold atReg;rw [hh];exact a.rank
  have path:=Run.more t₀ (.more t₂ (.more t₃ (.more t₄ (moved.append (.more t₅ (.one last))))))
  refine ⟨F,?_,keep,stable,aux,
    ⟨⟨post.one,post.neg,post.space⟩,g,t,h,post.br,post.bw,ownEnv E .inner (nat_fits sj),a.room,a.active⟩,has⟩
  rw [show 121+48*grand u=10+(65+(23+(3+(14+48*grand u+(5+1))))) by omega]
  exact path

#print axioms one

def RowSet (h : Mem b) (sc : Scalars P) (u : Input F P) (x : Sheet F P) (j : Nat) :=
  ∀k<j,Has sc h (grand u) (8*grand u+k) (x.book.p (atAxis (axes x) k))

theorem through (p : Placed prog pc) (s : Small b (pc+16))
    (slots : ∀i∈axes x,Slot sc M V (desc width (grand u)) m₀ (D₀ i) (x.book.p i) (L₀ i))
    (raw : WordRoll.Raw sc u x.harvest L₀) (cap : grand u≤R*width) (pos : 0<width)
    (k : Nat) (a : Header file.env (grand u) (axes x).length u.m R width j)
    (mj : j+k=(axes x).length)
    (q : Pool file.main (axes x) u D₀)
    (tab : WordRAM.Table file.aux V m₀ R width)
    (prior : RowSet file.main sc u x j) :
    ∃g, Run C I prog (atPC σ file pc) (.step (atPC σ g (pc+17))) ((121+48*grand u)*k+11) ∧
      Write.Stable file.main g.main ∧ g.aux=file.aux ∧
      Header g.env (grand u) (axes x).length u.m R width (axes x).length ∧
      RowSet g.main sc u x (axes x).length := by
  induction k generalizing file j with
  | zero=>
    rw [Nat.add_zero] at mj
    subst j
    have t:=branch (C:=C) (I:=I) (σ:=σ) p s a (Nat.le_refl _)
    rw [ite_eq_left rfl] at t
    have last:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:=file) (pr:=prog)
      (pc:=pc+1) (dest:=pc+17) (s.down (by omega)) (p 1 (by decide))
    have path:=Run.more t (.one last)
    exact ⟨_,path,.refl,rfl,a,prior⟩
  | succ k ih=>
    obtain ⟨G,r,keep,st,aux,hd,now⟩:=one (C:=C) (I:=I) (σ:=σ) p s a (by omega) q tab slots raw cap pos
    have pass : RowSet G.main sc u x (j+1):=by
      intro i mi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with l|rfl
      · exact (prior i l).kept keep (by omega)
      exact now
    obtain ⟨out,done,w,eq,hdr,yes⟩:=ih hd (by omega) (q.keep st a.space) (by rw [aux];exact tab) pass
    rw [Nat.mul_succ, Nat.add_comm (_*k),Nat.add_assoc]
    exact ⟨out,r.append done,
      ⟨fun i si ne j l=>(w.plane i si ne j l).trans (st.plane i si ne j l),w.main.trans st.main⟩,
      eq.trans aux,hdr,yes⟩

theorem runList (front tail : List Code) (space : Small b (front.length+16))
    (a : Header file.env (grand u) (axes x).length u.m R width 0)
    (q : Pool file.main (axes x) u D₀)
    (tab : WordRAM.Table file.aux V m₀ R width)
    (slots : ∀i∈axes x,Slot sc M V (desc width (grand u)) m₀ (D₀ i) (x.book.p i) (L₀ i))
    (raw : WordRoll.Raw sc u x.harvest L₀) (cap : grand u≤R*width) (pos : 0<width) :
    ∃g, Run C I (front++listAt front.length++tail) (atPC σ file front.length)
      (.step (atPC σ g (front.length+17))) ((121+48*grand u)*(axes x).length+11) ∧
      Write.Stable file.main g.main ∧ g.aux=file.aux ∧
      Header g.env (grand u) (axes x).length u.m R width (axes x).length ∧
      RowSet g.main sc u x (axes x).length :=
  through (fun i l=>WordBootCell.embedded _ _ _ i (by rw [lineLength];exact l))
    space slots raw cap pos _ a (Nat.zero_add _) q tab (by intro _ l;omega)

#print axioms runList

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

