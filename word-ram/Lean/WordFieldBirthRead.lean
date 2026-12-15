import WordFieldBirthAlbum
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



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}


def see (col:Nat) (ix:Expr):Expr:=.load .gram (lit 28) (lit col) ix
def row (ix:Expr) (col:Nat):Expr:=.load .gram (lit 13) ix (lit col)
def down (ix:Expr):Expr:=.add ix (.reg .scale)
def cursor:=down (.reg .old)
def markE:=see 18 cursor
def leader:=Expr.test markE (.reg .old) markE
def marked:=see 15 (down leader)
def home:=Expr.add (row .zero 3) cursor
def raw:=row (.reg .old) 0
def offsetE:=row leader 3
def tipE:=row leader 4
def same:=Low32.Chrono.Tint.eq (.reg .old) leader
def aIdle:=Expr.test same home .zero
def bIdle:=Expr.test same offsetE raw
def aBusy:=Expr.test marked .zero home
def bBusy:=Expr.test marked .zero tipE
def src:=Expr.test marked (.add (see 4 cursor) (.reg .labels)) leader
def cBusy:=row src 1
def origin:=row .zero 1
def waiting:=see 16 cursor

theorem seeRead (c:Const ρ) (le:slot≤33) (r:Reads H.main ρ e i):
    Reads H.main ρ (see slot e) (get H.main .gram 28 slot i):=by
  obtain ⟨_,v,l⟩:=r
  have t:1+2*slot=load (lit slot):=by revert slot;decide
  refine ⟨_,.load (c.literal _ (by decide)) (c.literal _ (by omega)) v,?_⟩
  rw [see,load,←t]
  simp only [Int.natAbs_natCast]
  have eq:load (lit 28)=57:=by decide
  omega
theorem rowRead (c:Const ρ) (le:slot≤33) (r:Reads H.main ρ e i):
    Reads H.main ρ (row e slot) (get H.main .gram 13 i slot):=by
  obtain ⟨_,v,l⟩:=r
  have t:1+2*slot=load (lit slot):=by revert slot;decide
  refine ⟨_,.load (c.literal _ (by decide)) v (c.literal _ (by omega)),?_⟩
  rw [row,load,←t]
  simp only [Int.natAbs_natCast]
  have eq:load (lit 13)=27:=by decide
  omega

theorem prior (c:Const ρ) (r:Reads H.main ρ e (i+1:Nat)):Reads H.main ρ (down e) i:=by
  obtain ⟨_,v,l⟩:=r
  have s:=v.fits
  have p:=Eval.add v (var_read c.neg) (by unfold Fits at *;omega)
  rw [show ((i+1:Nat):Int)+ -1=i by omega] at p
  exact ⟨_,p,by rw [down,load,load];omega⟩

theorem readBase (c:Const ρ) (ix:atReg ρ .old (i+1:Nat))
    (head:get H.main .gram 13 0 3=start) (room:Small b (start+i)):
    Reads H.main ρ home ((start+i:Nat):Int):=by
  have p:=rowRead (H:=H) c (slot:=3) (i:=0) (by decide) .zero
  rw [head] at p
  rw [Int.natCast_add]
  exact p.added (prior c (.reg ix)) (by rw [←Int.natCast_add];exact nat_fits room)

theorem shown (c:Const ρ) (ix:atReg ρ .old (i+1:Nat))
    (book:Archive H.main old N) (mi:i∈axes old):
    Reads H.main ρ leader ((boss old i+1:Nat):Int):=by
  have q:=seeRead (H:=H) c (slot:=18) (by decide) (prior c (.reg ix))
  rw [book.mark _ mi,shows] at q
  unfold boss
  cases m:old.line.mark (old.line.desk.s.g.block i) with
  | none=>rw [m] at q;exact q.yes (.reg ix)
  | some t=>
    rw [m] at q
    exact q.no (by simp [Low32.Ingest.dir];omega) q

theorem readSame (c:Const ρ) (ix:atReg ρ .old (i+1:Nat))
    (book:Archive H.main old N) (mi:i∈axes old):
    Reads H.main ρ same (bit (decide (i=boss old i))):=by
  have r:=shown c ix book mi
  obtain ⟨_,e,_⟩:=r
  have s:=e.fits
  have z:=Reads.equal c (Reads.reg ix) (shown c ix book mi) ix.small
    (show Small b (boss old i+1) by unfold Fits at s;unfold Small;omega)
  simpa only [same,Nat.add_left_inj] using z

#print axioms readSame
end Rise
end Account
end Bias
end WordRAM.Native
