import WordFieldCapGenerate
import WordFieldTrieWide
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






namespace Roster.Journal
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



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open Flat.Trie.Wide (Cabin)
structure Tally (h:Mem b) (N:Nat) (x:Sheet F P) (A D₀:Nat→Nat) : Prop where
  seen:SeenAt h N x
  tape:Tape h 4 (x.book.cs.filter (falling x))
  qty:x.book.cs.length≤N
  bound:∀k∈x.book.cs,k<N
  first:∀k∈queue x,get h .gram 13 (dir (Reopen.bud x.book k)) 1=A (Reopen.bud x.book k)
  last:∀k∈queue x,get h .gram 13 (dir (Reopen.tip x.book k)) 0=D₀ (Reopen.tip x.book k)
  fit:∀k∈queue x,A (Reopen.bud x.book k)<64*N ∧ D₀ (Reopen.tip x.book k)<64*N

theorem columns (s:Tally h N x A D₀) :
    Column h keyLine (64*N) (queue x).length (keyValue x) 600 ∧
    Column h aLine (64*N) (queue x).length (firstValue x A) 600 ∧
    Column h pLine (64*N) (queue x).length (lastValue x D₀) 600 := by
  have sz:(queue x).length≤N:=by rw [queue,List.length_reverse];exact Nat.le_trans (List.length_filter_le _ _) s.qty
  have count:∀ρ:Env b,Const ρ→atReg ρ .terms (64*N:Nat)→∃q,Eval h ρ (read0 4) (queue x).length q ∧ q≤600:=by
    intro ρ a _
    rw [queue,List.length_reverse]
    exact ⟨_,read a (by decide) s.tape,by decide⟩
  have mem:∀i<(queue x).length,keyValue x i∈queue x:=fun _ m=>Flat.axis_mem m
  refine ⟨⟨Nat.le_trans sz (by omega),fun i m=>Nat.lt_of_lt_of_le (s.bound _ (original (mem i m)).1) (by omega),count,?_⟩,
    ⟨Nat.le_trans sz (by omega),fun i m=>(s.fit _ (mem i m)).1,count,?_⟩,⟨Nat.le_trans sz (by omega),fun i m=>(s.fit _ (mem i m)).2,count,?_⟩⟩
  · intro ρ a _ i m r
    obtain ⟨_,q,l⟩:=fetchKey a s.tape i m r
    exact ⟨_,q,Nat.le_trans l (by decide)⟩
  · intro ρ a _ i m r
    have data:=(legs a s.seen (fetchKey a s.tape i m r) (original (mem i m)).1).2
    have result:=gram (literal a 13 (by decide)) data (literal a 1 (by decide))
    rw [s.first (atAxis (x.book.cs.filter (falling x)).reverse i) (mem i m)] at result
    obtain ⟨_,q,l⟩:=result
    exact ⟨_,q,Nat.le_trans l (by decide)⟩
  intro ρ a _ i m r
  have data:=(legs a s.seen (fetchKey a s.tape i m r) (original (mem i m)).1).1
  have result:=gram (literal a 13 (by decide)) data (literal a 0 (by decide))
  rw [s.last (atAxis (x.book.cs.filter (falling x)).reverse i) (mem i m)] at result
  obtain ⟨_,q,l⟩:=result
  exact ⟨_,q,Nat.le_trans l (by decide)⟩

def ticket (N:Nat) (x:Sheet F P) := 3*(Flat.Trie.charge 600 (64*N) (queue x).length+2)

theorem write (loc:Lines b pc (banner pc) prog) (atPc:σ.pc.val=pc)
    (c:Flat.Trie.Wide.Cabin root base N σ file) (src:Tally file.main N x A D₀) :
    ∃τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤ticket N x ∧ τ.pc.val=pc+78 ∧
      Screen base (3*N) σ τ file U ∧ Flat.Trie.Wide.Cabin root base N τ U ∧ Panels base τ N x A D₀ := by
  obtain ⟨keys,first,last⟩:=columns src
  have size:(queue x).length≤N:=by rw [queue,List.length_reverse];exact Nat.le_trans (List.length_filter_le _ _) src.qty
  have lo:=c.tree.low
  have sec:=c.secure
  have middle:Lines b pc (stroke keyLine 21 pc) prog:=leftPart (leftPart loc)
  have right:Lines b (pc+26) (stroke pLine 7 (pc+26)) prog:=rightPart (leftPart loc)
  have left:Lines b (pc+52) (stroke aLine 6 (pc+52)) prog:=rightPart loc
  obtain ⟨s₁,Y,i,e,le,p,h,d,_,slots⟩:=Flat.Trie.Wide.paint (C:=C) (I:=I) middle atPc c keys c.middle (by omega) (by omega)
  have z:Column Y.main pLine (64*N) (queue x).length (lastValue x D₀) 600:=by rw [h.main];exact last
  obtain ⟨s₂,Z,j,f,l,q,g,w,_,nums⟩:=Flat.Trie.Wide.paint (C:=C) (I:=I) right p d z d.right (by omega) (by omega)
  have y:Column Z.main aLine (64*N) (queue x).length (firstValue x A) 600:=by rw [g.main,h.main];exact first
  obtain ⟨s₃,V,t,r,m,endAt,bk,st,cnt,prices⟩:=Flat.Trie.Wide.paint (C:=C) (I:=I) left q w y w.left (by omega) (by omega)
  have fr:Screen base (3*N) σ s₃ file V:=by
    refine ⟨?_,bk.data.trans (g.data.trans h.data),bk.out.trans (g.out.trans h.out),
      fun a x y z v=>(bk.signed _ x y z v).trans ((g.signed _ x y z v).trans (h.signed _ x y z v)),
      bk.main.trans (g.main.trans h.main),bk.aux.trans (g.aux.trans h.aux)⟩
    intro k sk a b c t
    rw [bk.keep _ sk a b c (by omega),g.keep _ sk a b c (by omega),h.keep _ sk a b c (by omega)]
  refine ⟨_,_,_,(e.append f).append r,by unfold ticket;omega,endAt,fr,st,cnt,prices,?_,?_⟩
  · intro k mk
    rw [bk.keep _ (c.limit.down (by omega)) (by omega) (by omega) (by omega) (by omega),nums _ mk]
  intro k mk
  have fit:Small b (base+N+k):=c.limit.down (by omega)
  rw [bk.keep _ fit (by omega) (by omega) (by omega) (by omega),
    g.keep _ fit (by omega) (by omega) (by omega) (by omega),slots _ mk]

theorem prepared (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀)
    (ready:Flat.Trie.Wide.Cabin root base N σ file) (p:Panels base σ N x A D₀)
    (size:(queue x).length≤N) :
    View sc u x σ dec m V M (name x base) ∧ Mirrored σ N x := by
  have lo:=ready.tree.low
  have area:=ready.secure
  refine ⟨⟨by rw [ready.left,p.count],?_,?_⟩,?_⟩
  · rw [ready.right];exact ready.limit.down (by omega)
  · intro i k mk
    obtain ⟨lt,eq⟩:=List.getElem?_eq_some_iff.mp mk
    have key:keyValue x i=k:=by rw [keyValue,Cash.axis_eq lt,eq]
    have pair:=act.atKey a (show k∈queue x from List.mem_of_getElem? mk)
    rw [ready.left,ready.right]
    refine ⟨by omega,by omega,ready.limit.down (by omega),ready.limit.down (by omega),?_,?_,?_⟩
    · rw [p.first _ lt,firstValue,key];exact pair.1
    · rw [p.last _ lt,lastValue,key];exact pair.2
    rw [name,Nat.add_sub_cancel_left,key]
  intro i k mk
  obtain ⟨lt,eq⟩:=List.getElem?_eq_some_iff.mp mk
  rw [ready.left]
  refine ⟨by omega,ready.limit.down (by omega),?_⟩
  rw [show base+i+N=base+N+i by omega,p.keys _ lt,keyValue,Cash.axis_eq lt,eq]

theorem build (loc:Lines b pc (banner pc) prog) (atPc:σ.pc.val=pc)
    (c:Flat.Trie.Wide.Cabin root base N σ file) (src:Tally file.main N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) :
    ∃τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤ticket N x ∧ τ.pc.val=pc+78 ∧
      Screen base (3*N) σ τ file U ∧ Flat.Trie.Wide.Cabin root base N τ U ∧
      View sc u x τ dec m V M (name x base) ∧ Mirrored τ N x := by
  obtain ⟨Y,U,k,e,l,f,g,w,p⟩:=write (C:=C) (I:=I) loc atPc c src
  exact ⟨_,_,_,e,l,f,g,w,prepared a act w p (by rw [queue,List.length_reverse];exact Nat.le_trans (List.length_filter_le _ _) src.qty)⟩

#print axioms build
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
