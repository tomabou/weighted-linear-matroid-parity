import WordGaugePathNative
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}


structure Narrow (h : Mem b) (q : Tiles) (off : Nat) : Prop where
  active : ∀i∈q.ports,i≠q.t→get h .gram 8 0 i=off+q.key i+1
  pairs : ∀i∈q.ports,i≠q.t→get h .gram 8 9 i=q.pair i
  mate : ∀i∈q.ports,i≠q.t→i≠q.g→get h .gram 8 10 i=q.mate i

theorem Narrow.load {s : Log F P} {off : Nat} (physical : Narrow h q₀ off)
    (layout : q₀.Layout G) (names : s.Named q₀ off)
    (r : Route (Driven q₀ pool) (q₀.Join G) i p xs) :
    Map h q₀ s.desk.s.g.block xs p := by
  constructor
  · intro i j m
    obtain ⟨a,b,_,pair⟩:=layout.pairFacts (r.member m).1
    have mem:=(Tiles.listed.mp a).1
    rw [names _ mem b,physical.active i a b,physical.pairs i a b,pair];exact ⟨rfl,rfl⟩
  intro i j m ne
  obtain ⟨a,b,_,_⟩:=layout.pairFacts ((r.member m).1.swap)
  apply physical.mate _ a b
  rcases r.outgoing m with eq|⟨z,w⟩
  · exact False.elim (ne eq)
  exact w.2.2.1

variable {s : Log F P} {B : RebuildLive.State F (Lex P)} {mk : k∈B.w.keys}
  {δ : Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)
open Ordinary
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

local notation "Z" => (Log.shade (s.openArm B k mk δ q₀ pool r p xs) cells)
theorem narrow (run : Thread s B k g₀ r mk sc δ q₀ pool e p xs)
    (ok : Break s B k r g₀ mk sc δ) (lay : Inside q₀ G B k g₀)
    (seq : Along q₀ G pool g₀ e p xs)
    (a : Args file.env N e r p) (physical : Narrow file.main q₀ s.offset)
    (table : Relay.Table file.main)
    (prev : Used N s.desk.s (bud B.w k) p (parent file.main))
    (bound : bud B.w k<N) (len : q₀.units.length≤N)
    (room : ∀i,(Z).desk.s.g.role i=.plus → Small b ((Z).desk.s.g.block i+1))
    (code : Native.fetch prog σ=.execute false path) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) (582*N+91) ∧
      Delta file.main out ∧ Relay.Live out N (Z).desk.s := by
  have c:=chain seq.1 run.unique
  have m:=physical.load lay.layout (ok.named (width:=xs.length) (p:=p) lay) seq.1
  obtain ⟨y,op,fr,tb,stable⟩:=execute a c m table (Nat.le_trans run.bound len)
  have post := unfoldArm (mk:=mk) (l:=s) (δ:=δ) (q:=q₀) (pool:=pool) (r:=r) (xs:=xs) bound prev
  have exact₀:=dim (pool:=cells) post
  refine ⟨y,.one ?_,fr,tb,fun i mi=>(stable _ (room i mi)).trans (exact₀ i mi),room⟩
  unfold Tick;rw [code];exact .execute op
#print axioms narrow
end Trail
end WordRAM.Native.Low32.Chrono
