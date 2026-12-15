import WordGrowRosterBase
import WordGrowRosterPlanOK
import WordGiftBind

namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open Probe (Lines)
open StencilPort (header)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (Crossed moved)
open FieldCPU.Repair.Reseat (At)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n k N D w:Nat}
  {C:Codec F f} {I:InputROM b f} {H J:File b} {u:Input F P} {T:TensorBlocks.Table}
  {Y X:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code}
  {B D₀ N₀ E:List Nat} {l:Labels} {a:RollKernel.Recipe .rect (2*k) (4*k+1)}

def rosterAt (T:TensorBlocks.Table) (p:Nat):List Code:=
  anchor T p++(Bank.series loadFirst (p+66)++
    (emit repack (p+144)++Bank.series loadLast (p+236)))

theorem rosterLen (T:TensorBlocks.Table) (p:Nat):(rosterAt T p).length=258:=by
  simp only [rosterAt,List.length_append,anchorLen,Fuse.Bind.span,span,repackWidth];rfl

def room (n N:Nat):=n+cursorFee N+copyFee N
def amount (N:Nat):=500000*(N+1)

def Labels.out (l:Labels) (D N:Nat) (B D₀ N₀ E:List Nat):List Nat:=
  compose B D₀ N₀ E (D+14*N) (Pane.address D N l.slotR) (Pane.address D N l.slotC)
    (l.newR D N) (l.newC D N)

structure Intake (X:RollCode.Tape F) (l:Labels) (D N:Nat) (B D₀ N₀ E:List Nat):Prop where
  ready:Fetch X.ix (D+15*N) (B++D₀++N₀++E)
  valid:D+14*N∉B++D₀++N₀++E
  basis:B.length=l.basis
  nonbasis:N₀.length=l.nonbasis
  old:D₀.length=l.old
  other:E.length=l.old
  size:(l.out D N B D₀ N₀ E).length≤N

structure Complete (X Y:RollCode.Tape F) (l:Labels) (D N:Nat) (ls:List Nat):Prop where
  list:Fetch Y.ix (D+15*N) ls
  r12:Y.ix 12=Pane.key D N l.row
  r13:Y.ix 13=Pane.key D N l.col
  r14:Y.ix 14=l.top
  r16:Y.ix 16=D+11*N
  r17:Y.ix 17=Pane.address D N l.slotR
  r18:Y.ix 18=Pane.address D N l.slotC
  r19:Y.ix 19=l.newR D N
  r20:Y.ix 20=l.newC D N
  r21:Y.ix 21=D+15*N
  r24:Y.ix 24=D+14*N
  r26:Y.ix 26=D+15*N+ls.length
  mem:Y.mem=X.mem
  frame:∀i,(i<10∨26<i)→(i<D+15*N∨D+16*N≤i)→(i<D+48*N∨D+49*N≤i)→Y.ix i=X.ix i

theorem bankLim (cs:List Bank.Cmd) (n:Nat):Bank.price cs n≤Bank.price cs 0*(n+1):=by
  induction cs with
  | nil=>simp [Bank.price]
  | cons a cs ih=>
    simp only [Bank.price,Bank.bill,Nat.zero_add,Nat.mul_one,Nat.add_mul]
    omega

theorem charged (N:Nat):
    cursorFee N+6+Bank.price loadFirst (37*N)+copyFee N+Bank.price loadLast (37*N)≤amount N:=by
  have one:=bankLim loadFirst (37*N)
  have two:=bankLim loadLast (37*N)
  have wid:Bank.price loadFirst 0+Bank.price loadLast 0≤12000:=by decide
  have p:=Nat.mul_le_mul_right (37*N+1) wid
  rw [Nat.add_mul] at p
  unfold cursorFee copyFee amount
  omega

theorem sites (site:At pc (rosterAt T pc) prog) (cap:Small b (pc+258)):
    Lines b pc (anchor T pc) prog ∧ Lines b (pc+66) (Bank.series loadFirst (pc+66)) prog ∧
      Lines b (pc+144) (emit repack (pc+144)) prog ∧
      Lines b (pc+236) (Bank.series loadLast (pc+236)) prog:=by
  have g:=site.lines (rosterLen T pc) cap
  unfold rosterAt at g
  obtain ⟨f,m⟩:=Notify.segments g
  rw [anchorLen] at m
  obtain ⟨e,t⟩:=Notify.segments m
  rw [Fuse.Bind.span,show loadFirst.length=11 by rfl] at t
  obtain ⟨r,w⟩:=Notify.segments t
  rw [span,repackWidth] at w
  exact ⟨f,e,r,w⟩

#print axioms charged
#print axioms sites
end WordAudit.Foreign.Weave.Roster
