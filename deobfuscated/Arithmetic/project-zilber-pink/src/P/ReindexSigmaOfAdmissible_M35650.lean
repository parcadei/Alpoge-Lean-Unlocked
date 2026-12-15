import P.BasePointIdeal_M66504
import P.SquareCornerBounds_M00159

set_option autoImplicit false
namespace PolynomialMethods.U
open finite_scale_index

theorem reindex_sigma_of_admissible (h : B.paired_indices_of_signed_level_realization) : base_point_ideal := fun n L J m Λ Γ i c b p q u w V v => by
  have t : ∀ x k, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := fun x k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  have e : ∀ {x y}, x ≤ y → PolynomialMatrix_4.E 1 x ≤ A 1 y := fun {x y} l =>
    (t x x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 y).le)
  refine (h ⟨n, L, J, m⟩ Λ Γ i c b p q u w V v).imp_right fun k δ d => ?_
  have l := e (Nat.add_le_add_right (u (e (le_refl (δ + i)))) i)
  exact ⟨(k δ d).1, (k δ d).2.1.trans l, fun W o => ((k δ d).2.2 W o).imp fun _ ⟨⟨T, t, z⟩, s⟩ =>
    ⟨⟨T, fun f a => (t f a).imp fun _ y => ⟨y.1.trans l, y.2⟩, z⟩, s⟩⟩

end PolynomialMethods.U
