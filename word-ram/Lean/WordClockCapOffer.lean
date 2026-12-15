import WordClockCapStep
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

structure Offer (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (i j:Nat) (X:Lex P) : Prop where
  leg₁:7<i
  leg₂:7<j
  fit₁:Small b i
  fit₂:Small b j
  content:∃Z W, Quote sc u x X Z W ∧
    Alarm.Label sc (Ground u) V M mapping m (index σ i) Z ∧
    Alarm.Label sc (Ground u) V M mapping m (index σ j) W

theorem Offer.keep (a:Offer sc u x σ mapping m V M i j X) (e:Frame σ τ) :
    Offer sc u x τ mapping m V M i j X := by
  obtain ⟨i₀,j₀,si,sj,Z,W,c,d,e₀⟩:=a
  refine ⟨i₀,j₀,si,sj,Z,W,c,?_,?_⟩
  · rw [e.keep _ si (by omega) (by omega) (by omega) (by omega)];exact d
  rw [e.keep _ sj (by omega) (by omega) (by omega) (by omega)];exact e₀

theorem choose (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc+1)
    (e:Engine sc u H mapping K m r w V M)
    (off:Offer sc u x σ mapping m V M (index σ 3) (index σ 4) X)
    (inc:Offer sc u x σ mapping m V M (index σ 6) (index σ 7) Y) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=pc+6 ∧
      index τ 6=(if X≤Y then index σ 3 else index σ 6) ∧
      index τ 7=(if X≤Y then index σ 4 else index σ 7) ∧
      index τ 3=index σ 3 ∧ index τ 4=index σ 4 ∧ Frame σ τ ∧
      Engine sc u H' mapping K m r w V M ∧ t≤270+2427*r+209*w := by
  have cap:Small b (pc+9):=L.cap
  have pos:(next σ).pc.val=pc+2:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+3:=nextpc pos (cap.down (by omega))
  have fa:WordRAM.Native.fetch prog σ=.prepare refs:=by
    unfold WordRAM.Native.fetch;rw [atPc,L.line _ (show 1<9 by decide)];rfl
  have fb:WordRAM.Native.fetch prog (next σ)=.branch Alias.digitRow Alias.compareGram (pc+4):=by
    unfold WordRAM.Native.fetch;rw [pos,L.line _ (show 2<9 by decide)];rfl
  obtain ⟨_,_,h,a,b⟩:=off.content
  obtain ⟨_,_,j,c,d⟩:=inc.content
  rw [←value] at a b c d
  obtain ⟨t,run,fee,keep⟩:=h.aliased (C:=C) (I:=I) j e.table (.ptr 3) (.ptr 4) (.ptr 6) (.ptr 7)
    _ fa fb e.order e.covers a b c d e.size e.room
  let H':=setup σ H refs
  have ek:Engine sc u H' mapping K m r w V M:=⟨keep,e.order,e.covers,e.size,e.room⟩
  by_cases yes:X≤Y
  · rw [ite_eq_left yes] at run
    obtain ⟨τ,z,p,r6,r7,r3,r4,fr⟩:=take (C:=C) (I:=I) (H:=H') (σ:=go (next σ) (pc+4)) L
      (idx_eq (cap.down (by omega)))
    refine ⟨τ,H',_,run.append z,p,?_,?_,r3,r4,⟨fr.keep,fr.data,fr.out⟩,ek,by omega⟩
    · rw [ite_eq_left yes];exact r6
    rw [ite_eq_left yes];exact r7
  rw [ite_eq_right yes] at run
  let q:=go (next (next σ)) (pc+6)
  have jump:=L.issue (C:=C) (I:=I) (H:=H') (i:=3) (op:=.jump (pc+6)) (τ:=q)
    (show 3<9 by decide) pos' rfl rfl
  refine ⟨q,H',_,run.append (.one jump),idx_eq (cap.down (by omega)),?_,?_,rfl,rfl,
    ⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,ek,by omega⟩
  · rw [ite_eq_right yes];rfl
  rw [ite_eq_right yes];rfl

#print axioms choose
end Clock.Cap
end WordAudit

