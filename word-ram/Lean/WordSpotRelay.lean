import WordClockWire
import WordClockPrimerWarm
import WordClockRawServe
import WordFieldDeckRestore
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
variable {s t:Slots} {p d a b n m D N base off low high z i j k:Nat}
  {xs:List Nat} {ptr label:Nat→Nat}

open Lean.Grind ParityCode FieldCPU
variable {f pc:Nat} {F:Type} [Lean.Grind.Field F] [DecidableEq F]
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ:State b f} {H:File b}

abbrev Route:=Nat×Nat
def relay : List Route→Plot
| []=>copy 0 0
| (i,j)::xs=>copy i j ⋈ₛ relay xs
def relayTo (s:Slots) : List Route→Slots
| []=>s
| (i,j)::xs=>relayTo (write s i (s j)) xs

theorem copies (s:Slots) (xs:List Route):Paint (relay xs) s (relayTo s xs) (xs.length+1):=by
  induction xs generalizing s with
  | nil=>
    have e:Paint (copy 0 0) s (write s 0 (s 0)) 1:=.act _ _
    rw [show write s 0 (s 0)=s by funext i;simp [write];grind] at e
    exact e
  | cons r xs ih=>
    obtain ⟨i,j⟩:=r
    have e:Paint (copy i j) s (write s i (s j)) 1:=.act _ _
    exact (e.join (ih _)).le (by rw [List.length_cons];omega)

def park:List Route:=[(29,3),(30,4),(31,5),(35,6),(36,9)]
def align:List Route:=[(32,17),(33,9),(34,8)]
def reset:List Route:=[(19,1)]
def undo:List Route:=[(3,29),(4,30),(5,31),(6,35),(9,36)]

structure Copied (σ τ:State b f) (r:List Route):Prop where
  words:∀i,Small b i→index τ i=relayTo (index σ) r i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem relayRun {r:List Route} (L:Lines b pc (emit (relay r) pc) prog)
    (pos:σ.pc.val=pc) (small:Small b (peak (relay r)))
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (n+(r.length+1))):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤r.length+1 ∧
      τ.pc.val=pc+width (relay r) ∧ Copied σ τ r ∧ Arena.Low τ (n+j):=by
  obtain ⟨τ,j,run,le,eq,post,data,out⟩:=realize (C:=C) (I:=I) (H:=H) (copies (index σ) r) L
    small pos (fun _=>lo _) sm
  exact ⟨τ,j,run,le,eq,⟨post,data,out⟩,Arena.bound (s:=⟨σ,H⟩) lo lit run⟩

theorem Copied.keep {r:List Route} (v:Copied σ τ r) (i:Nat) (hi:Small b i)
    (absent:i∉r.map Prod.fst):index τ i=index σ i:=by
  rw [v.words i hi]
  generalize index σ=s
  clear v
  induction r generalizing s with
  | nil=>rfl
  | cons u r ih=>
    obtain ⟨d,g⟩:=u
    simp only [List.map_cons,List.mem_cons,_root_.not_or] at absent
    rw [relayTo,ih absent.2 _]
    simp [write,absent.1]

structure Parked (σ τ:State b f):Prop where
  a:index τ 29=index σ 3
  b₁:index τ 30=index σ 4
  c:index τ 31=index σ 5
  d:index τ 35=index σ 6
  e:index τ 36=index σ 9

theorem Copied.parked (v:Copied σ τ park) (sm:Small b 36):Parked σ τ:=by
  constructor<;>rw [v.words _ (sm.down (by decide))]<;>rfl

theorem Parked.move (v:Parked σ τ)
    (eq:∀i,29≤i→i≤36→index υ i=index τ i):Parked σ υ:=by
  constructor<;>rw [eq _ (by decide) (by decide)]<;>exact (by cases v;assumption)

theorem Parked.restore (v:Parked σ τ) (e:Copied τ υ undo) (sm:Small b 9)
    (q:i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=9):index υ i=index σ i:=by
  rw [e.words _ (sm.down (by omega))]
  rcases q with rfl|rfl|rfl|rfl|rfl
  · exact v.a
  · exact v.b₁
  · exact v.c
  · exact v.d
  exact v.e

#print axioms relayRun
end WordAudit.Clock.Agenda.Send
