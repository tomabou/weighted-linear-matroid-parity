import WordFieldReturnGate
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open Salary.Roster.Journal (Keyed)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}


def event (s:Frontline F P) (i j r:Nat):Birth F P:=
  ⟨s.desk,s.desk.indexedFork i j,s.desk.vacant,s.desk.vacant+1,r⟩

theorem egress (ready:Ready sc u x)
    (legal:u.Legal) (reach:Reach T sc u x) (post:Reach T sc u (x.next (x.line.joining i j)))
    (meet:x.line.desk.meet=some (i,j)) (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (fuse:x.line.desk.route x.line.mark (x.line.desk.indexedFork i j)=.fuse)
    (stem:x.line.desk.s.before (x.line.desk.indexedFork i j)=some r)
    (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (prev:atReg H.env .dig r) (vac:atReg H.env .tj x.line.desk.vacant)
    (cn:Const H.env) (bl:atReg H.env .blocks R) (wi:atReg H.env .width L)
    (side:∀v∈axes x,get H.main .gram 8 14 v=if v∈x.line.desk.shelf.rows then 0 else 1)
    (sn:Small b (physical u.n+1))
    (data:tracks H.main 0 (physical u.n) (block (event x.line i j r)))
    (live:Live H.main (physical u.n) x.line.desk.s)
    (idx:Index H.main (physical u.n) x.book) (hist:History H.main x.book (physical u.n))
    (cur:Present H.main (physical u.n) (axes x)):
    let g:=event x.line i j r
    let v:=ready.state.mounted.st.armed.ready.live
    Patch x.book (x.next (x.line.joining i j)).book none (some g) ∧
    Source H g i j R L ∧ Double.Valid (physical u.n) g v.family ∧
    Fork v.family i j g.fork ∧ Panel H.main (physical u.n) u x.book none g:=by
  intro g v
  have z:=v.forkRead meet same
  have p:Patch x.book (x.next (x.line.joining i j)).book none (some g):=by
    change Patch x.book (x.book.next x.line) none (some g)
    rw [Books.next,meet]
    have e:created x.line i j x.line.desk.vacant (x.line.desk.vacant+1)=some g:=by
      simp only [created,fuse,WordOrbit.Stamp.fresh,stem,Option.map_some];rfl
    rw [←e];exact WordOrbit.Stamp.join ..
  have sm:Small b (g.tip+2):=by
    have q: g.tip+1<physical u.n:=(p.bounds legal post).2.2.2.2
    exact sn.down (by omega)
  have s:g.fork.parent g.desk.s.g.block v.family.prev=some r:=stem
  have mer:r∈axes x:=v.live (z.incoming s).1
  refine ⟨p,⟨bl,wi,left,right,prev,vac,cn,rfl,side _ mer,sm⟩,
    ⟨rfl,fun _ m=>v.live m,(WordOrbit.Packed.high legal reach).2⟩,z,
    data,live,idx,hist,?_⟩
  exact cur.same (WordOrbit.Stamp.full ready)

#print axioms egress
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
