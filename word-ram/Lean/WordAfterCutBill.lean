import WordAfterCutRelease
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordRAM.Native.Low32
set_option maxRecDepth 8000

theorem logDouble {n:Nat} (pos:0<n):(2*n).log2=n.log2+1:=by
  have lo:=Nat.log2_self_le (Nat.ne_of_gt pos)
  have hi:n<2^(n.log2+1):=(Nat.log2_lt (Nat.ne_of_gt pos)).mp (by omega)
  have old:2^(n.log2+1)≤2*n:=by rw [Nat.pow_succ];omega
  have new:2*n<2^(n.log2+1+1):=by rw [Nat.pow_succ _ (n.log2+1)];omega
  have p:0<2*n:=by omega
  have low:¬(2*n).log2<n.log2+1:=fun h=>Nat.not_lt_of_ge old ((Nat.log2_lt (Nat.ne_of_gt p)).mp h)
  have top: (2*n).log2<n.log2+1+1:=(Nat.log2_lt (Nat.ne_of_gt p)).mpr new
  omega

theorem linearRoom (n N:Nat):room n N=n+66*N+40:=by
  unfold room WordAudit.Sweep.Seed.Band.work;omega

theorem invoice (N:Nat):charge N≤48+N*(1500+65*(2*N).log2):=by
  have flat:Chrono.Tint.load atAxis+60+53+43+2+65≤1500:=by decide
  by_cases pos:0<N
  · have hi:cost (2*N)+2+60≤1500+65*(2*N).log2:=by
      unfold cost Flat.Trie.costAt
      rw [logDouble (n:=2*N) (by omega)];omega
    have bd:=Nat.mul_le_mul_left N hi
    rw [Nat.mul_add,Nat.mul_comm N (cost _+2)] at bd
    unfold charge WordAudit.Sweep.Seed.Band.work
    omega
  have eq:N=0:=by omega
  subst N;decide

#print axioms invoice
#print axioms linearRoom
end WordRAM.Native.Pane.AfterCut.Roll
