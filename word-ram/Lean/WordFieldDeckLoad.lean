import WordGaugeDecoder
import WordGaugeSpray
import WordCPUFork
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

def flag (s:Frontline F P) (i:Nat) :=
  if s.desk.s.g.role i=.plus then if i∈s.desk.shelf.rows then 4 else 3
  else if s.desk.s.g.role i=.idle then if i∈s.desk.shelf.rows then 2 else 1 else 0

def lookup (k:Nat) := Expr.load .gram (lit 8) (lit k)
  (.load .gram (lit 8) (lit 12) (.reg .old))

def code (pc:Nat) : List Code :=
  [.ordinary (.lit (.reg 22) 0),
   .ordinary (.lit (.reg 26) 0),
   .ordinary (.le (.reg 19) (.reg 22) (pc+28)),
   .ordinary (.inc (.reg 23) (.reg 17)),
   .ordinary (.inc (.reg 24) (.reg 23)),
   .ordinary (.le (.reg 19) (.ptr 24) (pc+19)),
   .ordinary (.mov (.reg 25) (.ptr 23)),
   .ordinary (.mov (.ptr 21) (.reg 25)),
   .ordinary (.mov (.ptr 24) (.reg 18)),
   .capture .old (.reg 22),
   .branch (lookup 15) .zero (pc+13),
   .ordinary (.lit (.ptr 23) 3),
   .ordinary (.jump (pc+16)),
   .ordinary (.lit (.ptr 23) 0),
   .branch (lookup 16) .zero (pc+19),
   .ordinary (.lit (.ptr 23) 1),
   .ordinary (.le (.reg 25) (.reg 26) (pc+18)),
   .ordinary (.jump (pc+19)),
   .ordinary (.inc (.ptr 23) (.ptr 23)),
   .ordinary (.mov (.ptr 18) (.reg 17)),
   .ordinary (.inc (.reg 18) (.reg 18)),
   .ordinary (.mov (.ptr 18) (.reg 20)),
   .ordinary (.inc (.reg 18) (.reg 18)),
   .ordinary (.inc (.reg 20) (.reg 20)),
   .ordinary (.inc (.reg 21) (.reg 21)),
   .ordinary (.inc (.reg 22) (.reg 22)),
   .ordinary (.inc (.reg 17) (.reg 24)),
   .ordinary (.jump (pc+2))]

def Slot (pc a:Nat) (op:Code) : Prop := a<28 ∧ (code pc).getD a (.ordinary .abort)=op
def Go (C:Codec F f) (I:InputROM b f) (prog:List Code) (pc a t:Nat)
    (σ τ: State b f) (H U:File b) (cost:Nat) :=
  Run C I prog (atPC σ H (pc+a)) (.step (atPC τ U (pc+t))) cost

theorem Go.cat (x:Go C I prog pc a e σ τ H U q)
    (y:Go C I prog pc e t τ υ U Y k) :
    Go C I prog pc a t σ υ H Y (q+k) := Run.append x y

def wr (σ:State b f) (j z:Nat) : State b f :=
  {σ with ix:=ParityMachine.put σ.ix (idx b j) (idx b z)}

theorem read (sj:Small b j) (sz:Small b z) (si:Small b i):
    index (wr σ j z) i=if i=j then z else index σ i:=by
  change (if idx b i=idx b j then idx b z else σ.ix (idx b i)).val=_
  have e:idx b i=idx b j ↔ i=j:=by rw [Fin.ext_iff,idx_eq sj,idx_eq si]
  simp only [e];split
  · exact idx_eq sz
  rfl

theorem ptr (h:index σ j=i) : socket σ (.ptr j)=idx b i:=by
  subst i;exact Fin.ext (idx_eq (σ.ix (idx b j)).isLt).symm

theorem deref (h:index σ j=i) : labelAt σ (.ptr j)=index σ i:=by
  unfold labelAt;rw [ptr h];rfl

theorem sz (L:Lines b pc (code pc) prog) (g:Slot pc a op):Small b (pc+a):=
  (show Small b (pc+28) from L.cap).down (Nat.add_le_add_left (Nat.le_of_lt g.1) _)
theorem entry (L:Lines b pc (code pc) prog) (g:Slot pc a op) :
    prog.getD (pc+a) (.ordinary .abort)=op:=(L.line a g.1).trans g.2

theorem konst (L:Lines b pc (code pc) prog) (g:Slot pc a (.ordinary (.lit dst z)))
    (to:socket σ dst=idx b j) : Go C I prog pc a (a+1) σ (wr σ j z) H H 1:=by
  refine .one (inst (sz L g) (entry L g) (R:=.step _) ?_)
  change Next.step (si (go σ (pc+a)) dst z)=_
  have t:socket (go σ (pc+a)) dst=idx b j:=by cases dst <;>exact to
  unfold si; rw [t]
  simp only [next,go,idx_eq (sz L g),wr,Nat.add_assoc]

theorem move (L:Lines b pc (code pc) prog) (g:Slot pc a (.ordinary (.mov dst src)))
    (to:socket σ dst=idx b j) (val:labelAt σ src=z) : Go C I prog pc a (a+1) σ (wr σ j z) H H 1:=by
  refine .one (inst (sz L g) (entry L g) (R:=.step _) ?_)
  change Next.step (si (go σ (pc+a)) dst (labelAt (go σ (pc+a)) src))=_
  have t:socket (go σ (pc+a)) dst=idx b j:=by cases dst <;>exact to
  have v:labelAt (go σ (pc+a)) src=z:=by cases src <;>exact val
  rw [v]
  unfold si; rw [t]
  simp only [next,go,idx_eq (sz L g),wr,Nat.add_assoc]

theorem inc (L:Lines b pc (code pc) prog) (g:Slot pc a (.ordinary (.inc dst src)))
    (to:socket σ dst=idx b j) (val:labelAt σ src=z) : Go C I prog pc a (a+1) σ (wr σ j (z+1)) H H 1:=by
  refine .one (inst (sz L g) (entry L g) (R:=.step _) ?_)
  change Next.step (si (go σ (pc+a)) dst (labelAt (go σ (pc+a)) src+1))=_
  have t:socket (go σ (pc+a)) dst=idx b j:=by cases dst <;>exact to
  have v:labelAt (go σ (pc+a)) src=z:=by cases src <;>exact val
  rw [v]
  unfold si; rw [t]
  simp only [next,go,idx_eq (sz L g),wr,Nat.add_assoc]

theorem jump (L:Lines b pc (code pc) prog) (g:Slot pc a (.ordinary (.jump (pc+t)))) :
    Go C I prog pc a t σ σ H H 1:=.one (jumpAt (sz L g) (entry L g))

theorem test (L:Lines b pc (code pc) prog) (g:Slot pc a (.ordinary (.le dst src (pc+t))))
    (to:labelAt σ dst=j) (val:labelAt σ src=z) :
    Go C I prog pc a (if j≤z then t else a+1) σ σ H H 1:=by
  refine .one (inst (sz L g) (entry L g) (R:=.step _) ?_)
  have v:labelAt (go σ (pc+a)) src=z:=by cases src <;>exact val
  have w:labelAt (go σ (pc+a)) dst=j:=by cases dst <;>exact to
  change Next.step (if labelAt (go σ (pc+a)) dst≤labelAt (go σ (pc+a)) src
    then go (go σ (pc+a)) (pc+t) else next (go σ (pc+a)))=_
  rw [w,v]; split <;>simp only [go,next,idx_eq (sz L g),Nat.add_assoc]

#print axioms test
end WordRAM.Native.Low32.Deck
