import WordBiasWired
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)
open WordBootGate (captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {L R : Nat→Nat} {N : Nat} {left right : Adr}



open WordRAM.FieldCPU.Repair.Reseat (WiredHit Selected)
open ParityBud ParityRoute Reopen PortChart.Exit.RoundState
variable {τ:State b f} {J:File b} {ok : Rotor.Ready sc u a} {G E:PortLedger.Record}
    {bill:Bill} {post:Sheet F P}


open WordRAM.FieldCPU.Repair.Reseat (At Dispatch)
variable {state:Machine b f} {done alt:Nat} {tail:List Code}

theorem guaranteed (tr:Debit ok G post E bill) (tick:0<bill.ticks) :
    a.pre.time sc≠none := by
  cases tr.event with
  | edit | join | rise => exact False.elim ((Nat.lt_irrefl 0) tick)
  | pulse _ _ _ p => rw [Sheet.time,Sheet.cap,p.event.timed];simp
  | release _ _ _ _ _ evt _ _ _ => rw [Sheet.time,Sheet.cap,evt.timed];simp

theorem selectedGo (s:Selected sc a τ X) (p:Nat) : Selected sc a (go τ p) X := by
  unfold Selected at *
  cases e:(FiveScan.run (WordClockMin.task a)).winner <;> rw [e] at s <;> exact s

theorem engaged (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (size:maxPrice u W≤K) (step:ok.step=some post)
    (tr:Debit ok G post E bill) (tick:0<bill.ticks)
    (loc:At (done+16) (upgrade++tail) code) (pc:Small b (done+16+35))
    (d:Dispatch sc u a.pre H state dec N m r w K V M L R done alt)
    (cover:WordRoll.Covers dec (grand u))
    (room:RoomFor b 4 1 K w 1 1) (sm:Small b (m+1)) (low:Small b 66) :
    state.cpu.pc.val=done+16 ∧
    ∃D q V' M',Run C I code state
      (.step (atPC state.cpu D (done+16+35))) q ∧ q≤fee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ ReadyAt D (m+1) ∧ Low32.Const D.env ∧
      D.main .gram=(put state.file.main .gram 13 0 1 m) .gram ∧
      get D.main .gram 13 0 1=m ∧
      Focused sc u post V' M' dec (m+1) m ∧
      Resident sc (Ground u) V' M' dec (m+1) m (WordClockMin.o post) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      (go state.cpu (done+16+35)).pc.val=done+16+35 ∧
      ∃val, Selected sc a.pre (go state.cpu (done+16+35)) val := by
  rcases d with x|⟨here,σ,val,sel,wire⟩
  · exact False.elim (guaranteed tr tick x.2.1)
  obtain ⟨front,back,len,img⟩:=(loc.split (show upgrade.length=35 by rfl)).1
  obtain ⟨D,q,V',M',p,f,t,r,z,g,e,w,k,o⟩:= installed (C:=C) (I:=I) h input size step tr tick
    front back (pc.down (by omega)) (here.trans len) sel wire cover room sm low
  rw [img,←List.append_assoc,len]
  rw [len] at pc here
  exact ⟨here,D,q,V',M',p,f,t,r,z,g,e,w,k,o,idx_eq pc,val,selectedGo sel _⟩

#print axioms engaged
end Origin
end WordRAM.Native
