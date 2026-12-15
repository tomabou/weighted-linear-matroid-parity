import WordGiftTrack
import WordBootRestoredImage
import WordClockGuard

namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

open Cross (compare forkAt FrameIn Verdict)
theorem Roots.grow {v : Option (Nat×Nat)}
    (a : Roots H s name X n v) (le : n≤t) : Roots H s name X t v:=by
  intro i j e
  obtain ⟨x,y,w,na,nb⟩:=a i j e
  exact ⟨x,y,w.grow le fun _ _=>rfl,na,nb⟩

theorem fork (en : Enabled T sc inp s)
    (rows : tracks H.main 0 (physical inp.n) (number s.line.desk))
    (live : Relay.Live H.main (physical inp.n) s.line.desk.s)
    (pins : Roots H s name X n s.line.desk.meet)
    (hit : s.line.desk.meet=some (i,j))
    (loc : Lines b p (forkAt T q) prog)
    (pos : σ.pc.val=p) (addr : index σ (header T)=physical inp.n)
    (space : Small b (physical inp.n+1)) (room : Small b 66) :
    ∃G t,Run C I prog ⟨σ,H⟩
      (.step (atPC σ G (if s.line.desk.ancestorAt i=s.line.desk.ancestorAt j then q else p+4))) t ∧
      t≤180*physical inp.n+43 ∧ Keeps H G ∧ Roots G s name X n s.line.desk.meet :=by
  let A:=WordBootGate.save H .scale (-1)
  let B:=WordBootGate.save A .labels 1
  let G:=WordBootGate.save B .terms (physical inp.n)
  have cap : Small b (p+4):=loc.cap
  have a : Fits b (-1):=room.down (show (-1:Int).natAbs≤66 by decide)
  have d : Fits b 1:=room.down (show (1:Int).natAbs≤66 by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.scale)
    (cap.down (show p≤p+4 by omega)) (loc.line 0 (by change 0<4;decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.labels)
    (cap.down (show p+1≤p+4 by omega)) (loc.line 1 (by change 1<4;decide)) d
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg (header T))
    (cap.down (show p+2≤p+4 by omega)) (loc.line 2 (by change 2<4;decide))
  rw [show labelAt σ (.reg (header T))=physical inp.n from addr] at t₂
  have z : Const G.env:=⟨ownEnv A .labels d,ownEnv H .scale a,room⟩
  have n : atReg G.env .terms (physical inp.n):=ownEnv B .terms (nat_fits (space.down (by omega)))
  have v:=en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,hp,hq⟩:=(v.found hit).1
  have k:= (WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨l,r,_⟩:=pins _ _ hit
  obtain ⟨t,e,le⟩:=compare v hp hq k live rows z n space l r
  let eq:=s.line.desk.ancestorAt i=s.line.desk.ancestorAt j
  have ok:=cap.down (show p+3≤p+4 by omega)
  have y : Tick C I prog (atPC σ G (p+3))
      (chosen (Ordinary.go σ (p+3)) G (if eq then 0 else 1) 0 q) (t+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ (p+3)) G (prog.getD (idx b (p+3)).val _) _ _
    rw [idx_eq ok,loc.line 3 (by change 3<4;decide)]
    exact .branch e .zero
  have start : atPC σ H p=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have choose : chosen (Ordinary.go σ (p+3)) G (if eq then 0 else 1) 0 q =
      .step (atPC σ G (if eq then q else p+4)):=by
    unfold chosen atPC next Ordinary.go
    rw [idx_eq ok]
    by_cases h:eq
    · rw [ite_eq_left h,ite_eq_left (by decide),ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right (by decide),ite_eq_right h]
  rw [choose] at y
  rw [←start]
  exact ⟨G,_,.more t₀ (.more t₁ (.more t₂ (.one y))),by omega,⟨rfl,rfl,rfl,rfl⟩,pins⟩

#print axioms fork
end WordRAM.Native.Consult.Track

namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open Cross (forkAt FrameIn Verdict)
theorem classify (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (d : Display C x X σ n) (pins : Roots H s name X n s.line.desk.meet)
    (hit : s.line.desk.meet=some (i,j))
    (jump : Lines b ret [.ordinary (.jump p)] prog)
    (loc : Lines b p (forkAt T q) prog)
    (pos : σ.pc.val=ret) (small : Small b q)
    (head : Small b (header T)) (space : Small b (physical inp.n+1)) (room : Small b 66) :
    ∃G τ t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,G⟩) t ∧ t≤180*physical inp.n+44 ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Display C x X τ n ∧ Roots G s name X n s.line.desk.meet ∧ Verdict s τ p q:=by
  have cap : Small b (p+4):=loc.cap
  have ok : Small b (ret+1):=jump.cap
  have low:=StencilQuiet.low T
  have dim : index σ (header T)=physical inp.n:=
    (d.fixed _ head (.inr (.inr low))).trans buf.live.dim
  have start : atPC σ H ret=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have move:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dest:=p)
    (ok.down (show ret≤ret+1 by omega)) (jump.line 0 (by change 0<1;decide))
  rw [start] at move
  obtain ⟨G,t,z,le,fr,k⟩:=fork (C:=C) (I:=I) (σ:=Ordinary.go σ p)
    r.en r.rows r.live pins hit loc (idx_eq (cap.down (by omega))) dim space room
  let dest:=if s.line.desk.ancestorAt i=s.line.desk.ancestorAt j then q else p+4
  refine ⟨G,Ordinary.go (Ordinary.go σ p) dest,_,.more move z,by omega,r.restore fr,
    ⟨d.fixed,d.data,d.out,d.low⟩,k,?_⟩
  have atDest : (Ordinary.go (Ordinary.go σ p) dest).pc.val=dest:=by
    apply idx_eq;unfold dest;split <;> assumption
  unfold Verdict
  rw [atDest]
  by_cases h : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j
  · exact .inr ⟨ite_eq_left h,i,j,hit,h,by rw [Frontline.next,hit];simp [h]⟩
  exact .inl ⟨ite_eq_right h,by rw [Frontline.next,hit];simp [h],i,j,hit⟩

def goalBound (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (s : Sheet F P) (inp : Input F P) (n p q : Nat) :=
  n+(s.line.desk.domain .plus).length*bump a inp+p+4+q

def spent (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (s : Sheet F P) (inp : Input F P) (d : Nat) :=
  (s.line.desk.domain .plus).length*rate a inp d (highRows inp) (highWidth inp)+180*physical inp.n+52

theorem displayAt (d : Display C x X σ n) (le : n≤t) : Display C x X σ t:=
  ⟨d.fixed,d.data,d.out,fun i hi=>(d.low i hi).trans le⟩

theorem startAt (d : Start prog inp (pack x X pc) n) (le : n≤t) (r : p≤t) :
    Start prog inp (pack x X p) t:=
  ⟨⟨r,fun i=>(d.moves.2 i).trans le⟩,d.prog.trans le,d.rows.trans le,
    d.pairs.trans le,d.columns.trans le⟩

#print axioms classify
end WordRAM.Native.Consult.Track

namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open Cross (forkAt FrameIn)

def Choices (T : TensorBlocks.Table) (C : Codec F f) (inp : Input F P)
    (sc : Scalars P) (s : Sheet F P) (name : Nat→Nat) (S : FiveStore.Store F) (x : Ctrl F P)
    (Z : Tape F) (τ : State b f) (J : File b) (n : Nat) (Q : Slots) (V : Store)
    (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat) (prog : List Code) (exit p q : Nat) :=
  (τ.pc.val=exit ∧ s.line.desk.meet=none ∧ Saved C x Z τ n 2) ∨
  (τ.pc.val=q ∧ Display C x Z τ n ∧ Roots J s name Z n s.line.desk.meet ∧
    Start prog inp (pack x Z q) n ∧ ∃i j,s.line.desk.meet=some (i,j) ∧
      s.line.desk.ancestorAt i=s.line.desk.ancestorAt j ∧ s.line.next=some (s.line.joining i j)) ∨
  (τ.pc.val=p+4 ∧ Display C x Z τ n ∧ Open T C inp sc s name S x Z τ J n Q V M D₀ m K ∧
    Start prog inp (pack x Z (p+4)) n)

theorem dispatch (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (jump : Lines b (ret+1) [.ordinary (.jump p)] prog)
    (entry : Lines b p (forkAt T q) prog)
    (tab : a.tab=T) (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l (s.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (goalBound a s inp n p q))
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (head : Small b (header T)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory T inp.n) (physical inp.n)+1)) :
    let u₀:=goalBound a s inp n p q
    ∃ τ J Z t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ spent a s inp d ∧ FrameIn T inp sc s name S Z J u₀ top Q V M D₀ m K ∧
      Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) Z ∧ Same X Z ∧
      Choices T C inp sc s name S x Z τ J u₀ Q V M D₀ m K prog exit p q:=by
  intro u₀
  have g : Buffer a.tab S (physical inp.n) (width inp.n) (directory T inp.n) X:=by rw [tab];exact buf
  obtain ⟨τ,J,Z,t,z,run,le,le₀,banks,ve,same,_,pre,done,gram,pins⟩:=
    probe r.en weights L beginLoop size mem headers r.model r.small entries cur pos bank saved start
      (space.down (by unfold goalBound;omega)) g
  rw [tab] at ve
  have up : z≤u₀:=by unfold u₀ goalBound;omega
  have h:=r.transfer same space (by unfold goalBound;omega) banks gram
  change Stops C x Z s.line.desk.meet z ret exit τ at done
  cases act : s.line.desk.meet with
  | none=>
    rw [act] at done
    obtain ⟨end_,safe⟩:=done
    exact ⟨τ,J,Z,t,run,by unfold spent;omega,h,ve,same,.inl ⟨end_,act,
      safe.fixed,safe.data,safe.out,fun i hi ht=>(safe.low _ hi ht).trans up,safe.saved⟩⟩
  | some ij=>
    obtain ⟨i,j⟩:=ij
    rw [act] at done
    obtain ⟨last,dsp⟩:=done
    have lo:=r.dir.lo
    have sp : Small b (physical inp.n+1):=cap.down (by unfold Seal.slot;omega)
    obtain ⟨G,σ',c,branch,fee,v,d',pin,choice⟩:=classify (I:=env C inp weights) h ve
      (displayAt dsp up) (pins.grow up) act jump entry last (space.down (by unfold goalBound;omega)) head sp room
    refine ⟨σ',G,Z,_,run.append branch,by unfold spent;omega,v,ve,same,.inr ?_⟩
    rcases choice with ⟨pc₀,pair⟩|⟨pc₀,args⟩
    · have st:=startAt (p:=p+4) pre up (by unfold u₀ goalBound;omega)
      exact .inr ⟨pc₀,d',v.open d' st ve pair cap,st⟩
    exact .inl ⟨pc₀,d',pin,startAt pre up (by unfold u₀ goalBound;omega),args⟩

#print axioms dispatch
end WordRAM.Native.Consult.Track


namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}

open Cross (forkAt)

def first (T : TensorBlocks.Table) (front : List Code) (q : Nat) := front++forkAt T q
theorem firstSize (T : TensorBlocks.Table) (front : List Code) (q : Nat) :
    (first T front q).length=front.length+4:=by rw [first,List.length_append];rfl

def landing (T : TensorBlocks.Table) (front : List Code) (q : Nat) (rest : List Code) :=
  FieldCPU.Gift.Restore.exit T (first T front q)++rest

def locked (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (q exit : Nat) (rest : List Code)
    (T : TensorBlocks.Table) (front back : List Code) :=
  FieldCPU.Portal.Track.stationed a (landing T front q rest)
    {ex with appeal:=front.length} exit back

theorem shelter (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (q exit : Nat) (rest : List Code)
    (T : TensorBlocks.Table) (front back : List Code) :
    ∃tail,locked a ex q exit rest T front back=visit T (first T front q) (rest++tail):=by
  have put : landing T front q rest <+: locked a ex q exit rest T front back:=by
    unfold locked Portal.Track.stationed Portal.Track.program executable library Portal.Track.anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨tail,h⟩:=put
  exact ⟨tail,by rw [visitEq,←h,landing,List.append_assoc]⟩

def tail (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (q exit : Nat)
    (rest : List Code) : Tail:=⟨locked a ex q exit rest,fun T f r=>by
  obtain ⟨suffix,h⟩:=shelter a ex q exit rest T f r
  obtain ⟨g,e⟩:=prefixVisit T (first T f q) (rest++suffix)
  rw [h,e,first,List.append_assoc];exact List.prefix_append _ _⟩

theorem placed (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (q exit : Nat)
    (rest front back : List Code)
    (cap : Small b ((landing a.tab front q rest).length+140)) (stop : Small b exit) :
    let pc := (landing a.tab front q rest).length
    let prog := (tail a ex q exit rest).build a.tab front back
    Sequence a b (pc+5) (pc+101) (pc+114) (pc+14) (pc+23) exit prog ∧
    Lines b pc save prog ∧ Lines b (pc+23+1) [.ordinary (.jump front.length)] prog ∧
    Lines b front.length (forkAt a.tab q) prog ∧
    ∃post,prog=visit a.tab (first a.tab front q) (rest++post):=by
  intro pc prog
  obtain ⟨x,y,w⟩:=FieldCPU.Portal.Track.station (a:=a) (o:={ex with appeal:=front.length})
    (back:=back) cap stop
  obtain ⟨suffix,h⟩:=shelter a ex q exit rest a.tab front back
  obtain ⟨g,e⟩:=prefixVisit a.tab (first a.tab front q) (rest++suffix)
  change prog=_ at h
  refine ⟨y,w,x.yes,?_,suffix,h⟩
  rw [h,e]
  have p : first a.tab front q <+: landing a.tab front q rest:=by
    obtain ⟨v,z⟩:=prefixVisit a.tab (first a.tab front q) rest
    rw [visitEq] at z
    exact ⟨v,z.symm⟩
  exact ⟨cap.down (by rw [←List.length_append];exact p.length_le.trans (Nat.le_add_right ..)),
    WordBootCell.embedded front _ g⟩

#print axioms placed
end WordRAM.Native.Consult.Track


namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}

open FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart contactStart meeting)
variable {resume halt alt : Nat} {init extra : List Code} {ex₀ : Exits}
set_option maxRecDepth 9500

open Cross (forkAt FrameIn)

def zone (a : Recipe .rect (2*k) (4*k+1)) (ex₀ : Exits)
    (resume halt alt : Nat) (init extra : List Code) :=
  let f:=clockStart a ex₀ resume halt init
  let v:=Campus.lead a ex₀ resume halt (init++Campus.badge a.tab f)
  let d:=meeting a ex₀ resume halt v
  contactStart a ex₀ resume halt d (d+12) v (recovery d alt++extra)

structure Station (a : Recipe .rect (2*k) (4*k+1)) (b q exit : Nat)
    (front rest prog : List Code) : Prop where
  scan :
    let pc := (landing a.tab front q rest).length
    Sequence a b (pc+5) (pc+101) (pc+114) (pc+14) (pc+23) exit prog
  stash : Lines b (landing a.tab front q rest).length save prog
  route : Lines b ((landing a.tab front q rest).length+23+1) [.ordinary (.jump front.length)] prog
  arms : Lines b front.length (forkAt a.tab q) prog
  relay : ∃post,prog=visit a.tab (first a.tab front q) (rest++post)

theorem both (a : Recipe .rect (2*k) (4*k+1)) (ex₀ ex : Exits) (resume halt alt q exit : Nat)
    (init extra rest back : List Code)
    (cap : Small b ((landing a.tab (zone a ex₀ resume halt alt init extra) q rest).length+140))
    (stop : Small b exit) :
    Station a b q exit (zone a ex₀ resume halt alt init extra) rest
      (Campus.guarded a ex₀ resume halt alt (tail a ex q exit rest) init extra back):=by
  obtain ⟨x,y,z,w,t⟩:=placed a ex q exit rest (zone a ex₀ resume halt alt init extra) back cap stop
  exact ⟨x,y,z,w,t⟩

theorem onImage (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l (s.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q rest).length+140)) n)
    (space : Small b (goalBound a s inp n front.length q))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (head : Small b (header a.tab)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory a.tab inp.n) (physical inp.n)+1)) :
    let u₀:=goalBound a s inp n front.length q
    ∃ τ J Z t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ spent a s inp d ∧ FrameIn a.tab inp sc s name S Z J u₀ top Q V M D₀ m K ∧
      Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) Z ∧ Same X Z ∧
      Choices a.tab C inp sc s name S x Z τ J u₀ Q V M D₀ m K prog exit front.length q:=
  dispatch r weights site.scan site.stash site.route site.arms rfl size mem headers entries cur pos
    bank saved start space buf head room cap

#print axioms both
#print axioms onImage
end WordRAM.Native.Consult.Track
