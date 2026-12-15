import WordFieldDeckPaint
namespace WordRAM.Native.Low32.Deck
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Ingest (bit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b m n d t q i k r j N a z l e y x : Nat} {ρ : Env b} {h old out : Mem b}
open Ordinary
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (captureAt save ownEnv)
open Probe (index Lines)
open Pane (Directory key address)
variable {f D pc : Nat} {C : Codec F f} {I : InputROM b f}
  {σ τ υ : State b f} {H U Y : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P}
  {op:Code} {src dst:Adr}

structure Copy (σ τ:State b f) (a d x:Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  back:index τ d=a
  alias:index τ (d+1)=x
  same:∀j,Small b j→away j→j≠d→j≠d+1→index τ j=index σ j

theorem copy (L:Lines b pc (code pc) prog) (w:Width b a d x y z N) (p:Cursor σ a d x y z N)
    (tail:index σ 24=a+2):
    ∃τ,Go C I prog pc 19 2 σ τ H H 9 ∧ Copy σ τ a d x ∧ Cursor τ (a+3) (d+2) (x+1) (y+1) (z+1) N:=by
  obtain ⟨lo,hi,gap,cap,sx,size,lt⟩:=w
  let u0:=wr σ (d) (a)
  have h0 (j:Nat) (sj:Small b j):index u0 j=if j=d then a else index σ j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have g0:Go C I prog pc 19 20 σ u0 H H 1:=
    move (a:=19) (j:=d) (dst:=.ptr 18) (src:=.reg 17) L ⟨by decide,rfl⟩ (ptr (show index σ 18=d from by
      exact p.slot))
      (show index σ 17=a from by
      exact p.hdr)
  let u1:=wr u0 (18) (d+1)
  have h1 (j:Nat) (sj:Small b j):index u1 j=if j=18 then d+1 else index u0 j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have g1:Go C I prog pc 20 21 u0 u1 H H 1:=
    inc (a:=20) (j:=18) (dst:=.reg 18) (src:=.reg 18) L ⟨by decide,rfl⟩ rfl
      (show index u0 18=d from by
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact p.slot)
  let u2:=wr u1 (d+1) (x)
  have h2 (j:Nat) (sj:Small b j):index u2 j=if j=d+1 then x else index u1 j:=
    read (cap.down (by omega)) (sx.down (by omega)) sj
  have g2:Go C I prog pc 21 22 u1 u2 H H 1:=
    move (a:=21) (j:=d+1) (dst:=.ptr 18) (src:=.reg 20) L ⟨by decide,rfl⟩ (ptr (show index u1 18=d+1 from by
      rw [h1 _ (cap.down (by omega)),ite_eq_left rfl]))
      (show index u1 20=x from by
      rw [h1 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact p.tag)
  let u3:=wr u2 (18) (d+1+1)
  have h3 (j:Nat) (sj:Small b j):index u3 j=if j=18 then d+1+1 else index u2 j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have g3:Go C I prog pc 22 23 u2 u3 H H 1:=
    inc (a:=22) (j:=18) (dst:=.reg 18) (src:=.reg 18) L ⟨by decide,rfl⟩ rfl
      (show index u2 18=d+1 from by
      rw [h2 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h1 _ (cap.down (by omega)),ite_eq_left rfl])
  let u4:=wr u3 (20) (x+1)
  have h4 (j:Nat) (sj:Small b j):index u4 j=if j=20 then x+1 else index u3 j:=
    read (cap.down (by omega)) (sx.down (by omega)) sj
  have g4:Go C I prog pc 23 24 u3 u4 H H 1:=
    inc (a:=23) (j:=20) (dst:=.reg 20) (src:=.reg 20) L ⟨by decide,rfl⟩ rfl
      (show index u3 20=x from by
      rw [h3 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h2 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h1 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact p.tag)
  let u5:=wr u4 (21) (y+1)
  have h5 (j:Nat) (sj:Small b j):index u5 j=if j=21 then y+1 else index u4 j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have g5:Go C I prog pc 24 25 u4 u5 H H 1:=
    inc (a:=24) (j:=21) (dst:=.reg 21) (src:=.reg 21) L ⟨by decide,rfl⟩ rfl
      (show index u4 21=y from by
      rw [h4 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h3 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h2 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h1 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact p.backup)
  let u6:=wr u5 (22) (z+1)
  have h6 (j:Nat) (sj:Small b j):index u6 j=if j=22 then z+1 else index u5 j:=
    read (cap.down (by omega)) (size.down (by omega)) sj
  have g6:Go C I prog pc 25 26 u5 u6 H H 1:=
    inc (a:=25) (j:=22) (dst:=.reg 22) (src:=.reg 22) L ⟨by decide,rfl⟩ rfl
      (show index u5 22=z from by
      rw [h5 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h4 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h3 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h2 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h1 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact p.here)
  let u7:=wr u6 (17) (a+2+1)
  have h7 (j:Nat) (sj:Small b j):index u7 j=if j=17 then a+2+1 else index u6 j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have g7:Go C I prog pc 26 27 u6 u7 H H 1:=
    inc (a:=26) (j:=17) (dst:=.reg 17) (src:=.reg 24) L ⟨by decide,rfl⟩ rfl
      (show index u6 24=a+2 from by
      rw [h6 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h5 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h4 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h3 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h2 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h1 _ (cap.down (by omega)),ite_eq_right (by omega)]
      rw [h0 _ (cap.down (by omega)),ite_eq_right (by omega)]
      exact tail)

  have g8:Go C I prog pc 27 2 u7 u7 H H 1:=jump L ⟨by decide,rfl⟩
  have eq (j:Nat) (sj:Small b j):index u7 j=
    if j=17 then a+3 else if j=22 then z+1 else if j=21 then y+1 else if j=20 then x+1
    else if j=18 then d+2 else if j=d+1 then x else if j=d then a else index σ j:=by
    rw [h7 j sj,h6 j sj,h5 j sj,h4 j sj,h3 j sj,h2 j sj,h1 j sj,h0 j sj]
    split <;> (repeat first | rfl | split) <;>omega
  refine ⟨u7,(((((((g0.cat g1).cat g2).cat g3).cat g4).cat g5).cat g6).cat g7).cat g8,⟨rfl,rfl,?_,?_,?_⟩,?_⟩
  · rw [eq _ (cap.down (by omega))];(repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl] | rfl)
  · rw [eq _ (cap.down (by omega))];(repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl] | rfl)
  · intro i si v m n
    unfold away at v
    rw [eq i si];(repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl] | rfl)
  constructor <;>rw [eq _ (cap.down (by omega))] <;>
    (repeat first | rfl | exact p.count | exact p.zero | rw [ite_eq_left rfl] | rw [ite_eq_right (by omega)])

#print axioms copy
end WordRAM.Native.Low32.Deck
