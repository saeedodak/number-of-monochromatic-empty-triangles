import Lax331100.Quadratic
import Lax331100Proofs.Packing
import Lax331100Proofs.Counting

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull

theorem many_sides : ManySides := by
  obtain ⟨E,ex⟩ := enough_exists
  let G := 1000000+E
  let K := 1000000000000*G
  let H := 1000000*(1000000*G)
  let h := 4096+8*H
  let M := 25600*h + 32*G^2
  let N := 3+K+25600*h+8*G
  have large : 4096 ≤ h := by unfold h; omega
  have hg : 1000000 ≤ G := by unfold G; omega
  have many : 200*E ≤ K := by unfold K G; omega
  refine ⟨M,N,by unfold M; omega,?_⟩
  intro n hn S
  unfold N at hn
  by_contra! thin
  have t : 25600*h*S.sides.card < n^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) thin
  have u : 32*G^2*S.sides.card < n^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) thin
  have hull (T) (ht : Supported S T) : G*T.card ≤ n := by
    by_contra! b
    exact u.not_ge (large_hull S T ht G (by omega) b.le).1
  obtain ⟨a⟩ := axes_exist S
  obtain ⟨d⟩ := split_exists a (by omega)
  obtain ⟨D⟩ := d.duo H h large (by unfold h; omega) (by omega) t
  exact impossible D (by omega) ex hg (K := K) rfl (by omega) many rfl hull

/--
---
conclusion: Lax331100.Quadratic.main
---
Dense contacts in both directions force a contradiction by selecting
supported polygons at decreasing scales. The uniform side bound then
gives the claimed triangle bound by counting up to three sides per triangle.
-/
theorem main : Lax331100.Counting.JointBound := sides_to_joint many_sides

end Lax331100Proofs.Direct
