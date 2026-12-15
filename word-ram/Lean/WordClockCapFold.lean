import WordClockCapOffer
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Cap
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}



variable {X Y:Lex P}


variable {amount:Nat→Lex P}

def winBy (amount:Nat→Lex P) (i j:Nat) := if amount i≤amount j then i else j

def champ (amount:Nat→Lex P) (j:Nat) (xs:List Nat) :=
  xs.foldl (fun a b=>winBy amount b a) j

structure Bundle (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (amount:Nat→Lex P) (i j k:Nat) : Prop extends
    Offer sc u x σ mapping m V M i j (amount k) where
  address:name i=k

theorem Bundle.keep (a:Bundle sc u x σ mapping m V M name amount i j k) (e:Frame σ τ) :
    Bundle sc u x τ mapping m V M name amount i j k := ⟨a.toOffer.keep e,a.address⟩

structure Tape (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (amount:Nat→Lex P) (xs:List Nat) : Prop where
  limit:index σ 5=index σ 3+xs.length
  bound:Small b (index σ 4+xs.length)
  seq:∀i k,xs[i]?=some k→
    Bundle sc u x σ mapping m V M name amount (index σ 3+i) (index σ 4+i) k

theorem Tape.nextStep (p:Tape sc u x σ mapping m V M name amount (i::xs))
    (e:Frame σ τ) (fit:Small b 5) (a:index τ 3=index σ 3+1) (d:index τ 4=index σ 4+1) :
    Tape sc u x τ mapping m V M name amount xs := by
  have l:=p.limit
  have b:=p.bound
  simp only [List.length_cons] at l b
  constructor
  · rw [e.keep 5 fit (by decide) (by decide) (by decide) (by decide),a,l];omega
  · rw [d,Nat.add_assoc,Nat.add_comm 1];exact b
  intro t n atT
  rw [a,d,Nat.add_assoc,Nat.add_assoc (index σ 4),Nat.add_comm 1]
  exact (p.seq (t+1) n (by simpa using atT)).keep e

theorem cycle (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc)
    (e:Engine sc u H mapping K m r w V M)
    (p:Tape sc u x σ mapping m V M name amount (i::xs))
    (inc:Bundle sc u x σ mapping m V M name amount (index σ 6) (index σ 7) j) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=pc ∧
      Tape sc u x τ mapping m V M name amount xs ∧
      Bundle sc u x τ mapping m V M name amount (index τ 6) (index τ 7) (winBy amount i j) ∧
      ((index τ 6=index σ 6 ∧ index τ 7=index σ 7) ∨
       (index τ 6=index σ 3 ∧ index τ 7=index σ 4)) ∧ index τ 3=index σ 3+1 ∧ index τ 4=index σ 4+1 ∧
      Frame σ τ ∧ Engine sc u H' mapping K m r w V M ∧ t≤274+2427*r+209*w := by
  have cap:Small b (pc+9):=L.cap
  have o:Bundle sc u x σ mapping m V M name amount (index σ 3) (index σ 4) i:=p.seq 0 i rfl
  have lim:=p.limit
  have room:=p.bound
  rw [List.length_cons] at lim room
  have op:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 5) (.reg 3) stop) (show 0<9 by decide) atPc rfl ?_
    change Next.step (if index σ 5≤index σ 3 then _ else _)=_
    rw [ite_eq_right (by omega)]
  have pos:(next σ).pc.val=pc+1:=nextpc atPc (cap.down (by omega))
  have same:Frame σ (next σ):=⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩
  obtain ⟨υ,Y,t,run,c6,w6,w7,s3,s4,fr,ek,fee⟩:=choose (C:=C) (I:=I) L pos e (o.toOffer.keep same) (inc.toOffer.keep same)
  have a:index υ 3=index σ 3:=s3
  have d:index υ 4=index σ 4:=s4
  have one:Small b (index υ 3+1):=(inside σ 5).down (by omega)
  have two:Small b (index υ 4+1):=room.down (by omega)
  obtain ⟨τ,z,cp,r6,r7,r3,r4,endf⟩:=bump (C:=C) (I:=I) (H:=Y) L c6 one two
  have total:Frame σ τ:=(show Frame σ υ from ⟨fr.keep,fr.data,fr.out⟩).trans endf
  refine ⟨τ,Y,_,.more op (run.append z),cp,p.nextStep total (cap.down (by omega)) (by omega) (by omega),?_,?_,by omega,by omega,total,ek,by omega⟩
  · rw [r6,r7,w6,w7,winBy]
    split
    · exact o.keep total
    exact inc.keep total
  rw [r6,r7,w6,w7]
  split
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem fold (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (e:Engine sc u H mapping K m r w V M)
    (p:Tape sc u x σ mapping m V M name amount xs)
    (inc:Bundle sc u x σ mapping m V M name amount (index σ 6) (index σ 7) j) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=stop ∧
      Bundle sc u x τ mapping m V M name amount (index τ 6) (index τ 7) (champ amount j xs) ∧
      ((index τ 6=index σ 6 ∧ index τ 7=index σ 7) ∨
       (∃z,z<xs.length∧index τ 6=index σ 3+z ∧ index τ 7=index σ 4+z)) ∧
      Frame σ τ ∧ Engine sc u H' mapping K m r w V M ∧ t≤1+xs.length*(274+2427*r+209*w) := by
  induction xs generalizing σ H j with
  | nil =>
    refine ⟨go σ stop,H,1,.one (L.issue (i:=0) (op:=.le (.reg 5) (.reg 3) stop)
      (show 0<9 by decide) atPc rfl ?_),idx_eq fin,inc.keep (Frame.changePc σ stop),
      .inl ⟨rfl,rfl⟩,Frame.changePc σ stop,e,by simp⟩
    change Next.step (if index σ 5≤index σ 3 then _ else _)=_
    rw [ite_eq_left (show index σ 5≤index σ 3 from Nat.le_of_eq p.limit)]
  | cons i xs ih =>
    obtain ⟨υ,Y,s,a,atU,h,bb,src,r3,r4,fr,ey,fee⟩:=cycle (C:=C) (I:=I) L atPc e p inc
    obtain ⟨τ,Z,t,z,atT,bc,prev,fs,ez,lim⟩:=ih atU ey h bb
    refine ⟨τ,Z,_,a.append z,atT,bc,?_,fr.trans fs,ez,?_⟩
    · rw [List.length_cons]
      rcases prev with ⟨s6,s7⟩|⟨z,h,e6,e7⟩
      · rw [s6,s7];rcases src with old|new
        · exact .inl old
        exact .inr ⟨0,by omega,new⟩
      exact .inr ⟨z+1,by omega,by omega,by omega⟩
    rw [List.length_cons,Nat.succ_mul];omega

#print axioms fold
end Clock.Cap
end WordAudit

