import WordHighCatalog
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

open Reentry (ReadyFile)
open WordBootGate (captureAt)
open Probe (index)

def cutCount:Expr:=.quot (.add (.load .gram (.reg .labels) (.load .gram (lit 3) .zero .zero) .zero)
    (.mul (.reg .scale) (.reg .outer))) (.add (.reg .labels) (.reg .labels))

def initial (header:Nat):List Code:=
  [.capture .outer (.reg header),.compute false .outer (.add (.reg .outer) (.reg .labels)),
    .compute false .inner cutCount,.compute false .seen (.reg .hit),.lit .old 0]

theorem counted (chart:Chart x D.main N) (lt:0<(axes x).length) (cn:Const D.env)
    (bound:Small b (2*N+2*x.book.cs.length)) (baseN:atReg D.env .outer N) :
    Eval D.main D.env cutCount x.book.cs.length 21:=by
  have load₀:Eval D.main D.env (.load .gram (lit 3) .zero .zero)
      (dir (atAxis (axes x) 0)) 10:=by
    rw [←chart.idx.ptr _ lt]
    exact .load (cn.literal 3 (by decide)) zero_read zero_read
  have load₁:=Eval.load (a:=.gram) (var_read cn.one) load₀ zero_read
  rw [chart.ext.rev _ lt,Low32.Flat.addr,Nat.add_zero] at load₁
  have neg:=Eval.mul (h:=D.main) (var_read cn.neg) (var_read baseN) (bound.down (by omega))
  have sum:=Eval.add load₁ neg (bound.down (by omega))
  exact .quot sum (.add (var_read cn.one) (var_read cn.one) (cn.fits (by decide)))
    (by decide) (by omega) (nat_fits (bound.down (by omega)))

theorem initializeAt (front tail:List Code) (header:Nat)
    (pc:Small b (front.length+4)) (count:index σ header+1=N)
    (chart:Chart x D.main N) (lt:0<(axes x).length) (reg:ReadyFile D m)
    (cap:Small b (2*N+2*x.book.cs.length)) :
    ∃E,Run C I (front++initial header++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+5))) 35 ∧
      Control E m m N 0 x.book.cs.length ∧ E.main=D.main ∧ E.aux=D.aux ∧
      (∀V M r w K,TripleTable D V M m r w K→ TripleTable E V M m r w K):=by
  let L:=save D .outer (index σ header)
  let Y:=save L .outer N
  let R:=save Y .inner x.book.cs.length
  let S:=save R .seen m
  let E:=save S .old 0
  have ent (k:Nat) (hk:k<5):=WordBootCell.embedded front (initial header) tail k hk
  have ok (k:Nat) (hk:k<5):=pc.down (show front.length+k≤front.length+4 by omega)
  have t0:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.outer) (a:=.reg header)
    (ok 0 (by decide)) (ent 0 (by decide))
  have sz:=nat_fits (cap.down (show N≤2*N+2*x.book.cs.length by omega))
  have cfg:=reg.constants
  have a:atReg L.env .outer (index σ header):=ownEnv D .outer (nat_fits (cap.down (by omega)))
  have nextN:Eval L.main L.env (.add (.reg .outer) (.reg .labels)) N 3:=by
    rw [←count,Int.natCast_add]
    exact .add (var_read a) (var_read (show atReg L.env .labels 1 from cfg.one)) (cap.down (by omega))
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.outer)
    (ok 1 (by decide)) (ent 1 (by decide)) nextN sz
  have v:atReg Y.env .outer N:=ownEnv L .outer sz
  have step:=counted (D:=Y) chart lt ⟨cfg.one,cfg.neg,cfg.space⟩ cap v
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.inner)
    (ok 2 (by decide)) (ent 2 (by decide)) step step.fits
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=R) (r:=.seen)
    (ok 3 (by decide)) (ent 3 (by decide)) (var_read reg.hit) reg.hit.fit
  have t4:=litAt (C:=C) (I:=I) (σ:=σ) (H:=S) (dst:=.old) pc (ent 4 (by decide)) (z:=0)
    (cfg.fits (by decide))
  exact ⟨E,.more t0 (.more t1 (.more t2 (.more t3 (.one t4)))),
    ⟨⟨⟨ownEnv S .old (cfg.fits (by decide)),reg.hit,reg.blk,reg.dig,ownEnv Y .inner step.fits,v⟩,
      cfg.one,cfg.neg,cfg.space⟩,ownEnv R .seen reg.hit.fit⟩,rfl,rfl,
    fun _ _ _ _ _ a=>⟨a.br,a.bw,a.aux,a.main,a.norm,a.size⟩⟩

def switch:List Code:=
  [.compute false .inner (.add (.reg .seen) (.mul (.reg .scale) (sourceRow (.reg .labels)))),
   .lit .old 0]

theorem switchAt (front tail:List Code) (pc:Small b (front.length+1))
    (reg:Control D m start N i n) (t:Nat) (eq:base+t=start)
    (read:get D.main .gram 13 1 0=base) (tb:TripleTable D V M m r w K) :
    ∃E,Run C I (front++switch++tail) (atPC σ D front.length) (.step (atPC σ E (front.length+2))) 37 ∧
      Control E m start N 0 t ∧ TripleTable E V M m r w K ∧ E.main=D.main ∧ E.aux=D.aux:=by
  let A:=save D .inner t
  let E:=save A .old 0
  have cfg:=reg.const
  have sz:=reg.beginAt.small
  have read₀:Eval D.main D.env (sourceRow (.reg .labels)) base 30:=by
    rw [←read];exact .load (cfg.literal _ (by decide)) (var_read cfg.one) zero_read
  have n:=Eval.mul (var_read cfg.neg) read₀ (sz.down (by omega))
  have s:=Eval.add (var_read reg.beginAt) n (sz.down (by omega))
  rw [show (start:Int)+(-1:Int)*(base:Int)=t by omega] at s
  have e (k:Nat) (hk:k<2):=WordBootCell.embedded front switch tail k hk
  have t0:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.inner)
    (pc.down (show front.length+0≤front.length+1 by omega)) (e 0 (by decide)) s s.fits
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.old)
    pc (e 1 (by decide)) (z:=0) (cfg.fits (by decide))
  exact ⟨E,.more t0 (.one t1),
    ⟨⟨⟨ownEnv A .old (cfg.fits (by decide)),reg.dst,reg.blk,reg.dig,ownEnv D .inner s.fits,reg.top⟩,
      cfg.one,cfg.neg,cfg.space⟩,reg.beginAt⟩,⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,rfl,rfl⟩

#print axioms initializeAt
#print axioms switchAt

open Reentry (Restarted source size)
open Low32.Salary.Gather (desc)
open PortBill (physical)

def output (c:Cursor sc u) := size c+(after c).book.cs.length+(axes (after c)).length
def phaseFee (c:Cursor sc u) (r w:Nat) :=
  72+Batch (after c).book.cs.length (size c) r w+
     Batch (axes (after c)).length (size c+(after c).book.cs.length) r w
def program (header pc:Nat) := initial header ++ loopAt true (pc+5) ++ switch ++ loopAt false (pc+32)

theorem slots (header pc:Nat) : (program header pc).length=57:=by
  simp only [program,List.length_append,length];rfl

theorem startup (en:Enabled T sc u (after c)) (wgt:WordSize.Axis.Integers sc u p)
    (s:Restarted c D r w K V M)
    (chart:Chart (after c) D.main (physical u.n+1))
    (fit:3*maxPrice u p≤K)
    (cap:Small b (2*(physical u.n+1)+2*(after c).book.cs.length)) (room:RoomFor b 3 1 K w 1 1)
    (sm:Small b (output c))
    (front tail:List Code) (header:Nat)
    (len:index σ header=physical u.n) (pc:Small b (front.length+56)):
    ∃E q V' M',Run C I (front++program header front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+57))) q ∧ q≤phaseFee c r w ∧
      TripleTable E V' M' (output c) r w K ∧
      Control E (output c) (size c) (physical u.n+1) (axes (after c)).length (axes (after c)).length ∧
      E.main .gram=D.main .gram ∧ Intact V M (size c) V' M' ∧
      Catalog sc u (after c) V' M' (desc w (grand u)) (source c) (size c) (axes (after c)).length:=by
  let T₁:=initial header
  let T₂:=loopAt true (front.length+5)
  let T₃:=loopAt false (front.length+32)
  let F₁:=front++T₁
  let F₂:=F₁++T₂
  let F₃:=F₂++switch
  have h₁:F₁.length=front.length+5:=by unfold F₁;rw [List.length_append];rfl
  have h₂:F₂.length=front.length+30:=by unfold F₂;rw [List.length_append,h₁,length]
  have h₃:F₃.length=front.length+32:=by unfold F₃;rw [List.length_append,h₂];rfl
  have cover:WordRoll.Covers (desc w (grand u)) (grand u):=by
    intro z i e;unfold desc at e;split at e
    · simp only [Option.some.injEq] at e;omega
    contradiction
  have dense:=Low32.Chrono.dense en.reached.authorized.1 (WordOrbit.Packed.renew c)
  have id:=WordRoll.size en.reached
  have pos:0<(axes (after c)).length:=by
    rw [id]
    have:=en.big
    unfold remaining PortController.span;omega
  have tall:source c+(axes (after c)).length=size c:=by rw [id];rfl
  have price:Bases (after c) D (source c):=fun i mi=>s.dir.row i mi
  obtain ⟨B,t₀,g₀,m₀,_,tab⟩:=initializeAt (C:=C) (I:=I) (σ:=σ) front (T₂++switch++T₃++tail) header
    (pc.down (by omega)) (congrArg Nat.succ len) chart pos s.env cap
  obtain ⟨cc,bb⟩:=fromGram chart price (E:=B) (by rw [m₀])
  have le:size c+(after c).book.cs.length≤output c:=by unfold output;omega
  obtain ⟨Y,q₁,V₁,M₁,t₁,c₁,tb₁,g₁,m₁,i₁,a₁⟩:=cutsAt (C:=C) (I:=I) (σ:=σ) en wgt
    (startStock s) fit cover cc bb g₀ (tab _ _ _ _ _ s.reset.store) cap room (sm.down le)
    F₁ (switch++T₃++tail) (pc.down (by omega))
  have prev:get Y.main .gram 13 1 0=source c:=by
    have h:=price 0 ((dense _).mpr pos)
    unfold get;rw [m₁,m₀];exact h
  obtain ⟨Z,t₂,g₂,tb₂,m₂,_⟩:=switchAt (C:=C) (I:=I) (σ:=σ) F₂ (T₃++tail)
    (pc.down (by omega)) g₁ _ tall prev tb₁
  have same:Z.main .gram=D.main .gram:=by rw [m₂,m₁,m₀]
  obtain ⟨cc',bb'⟩:=fromGram chart price same
  obtain ⟨E,q₂,V₂,M₂,t₃,c₂,tb₃,g₃,m₃,i₂,a₂⟩:=bodyAt (C:=C) (I:=I) (σ:=σ) en wgt
    a₁ fit cover cc' bb' dense g₂ tb₂ room sm F₃ tail (pc.down (by omega))
  rw [h₁] at t₁
  rw [h₂] at t₂
  rw [h₃] at t₃
  simp only [program,F₃,F₂,F₁,T₃,T₂,T₁,List.append_assoc] at t₀ t₁ t₂ t₃ ⊢
  exact ⟨E,_,V₂,M₂,t₀.append (t₁.append (t₂.append t₃)),by unfold phaseFee;omega,
    tb₃,g₃,m₃.trans same,i₁.trans (by omega) i₂,a₂⟩

#print axioms startup
end WordRAM.Native.Centers
