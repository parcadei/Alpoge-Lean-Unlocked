import P.HomogeneousSumEqModIffAevalEq_M50566
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open E291425 (finrank_adjoin_le_card_of_galois_labels Place_1)
def analytic_bound_of_arithmetic_data (m : ℕ → ℕ) : Subfield (Germ root_coroot_span Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in root_coroot_span, c * finrank_adjoin_le_card_of_galois_labels base_field (exists_finite_level_representatives u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), level_representative_mul a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (product_preserves_vanishing_order (exists_finite_level_representatives a n) (exists_finite_level_representatives b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), representative_add a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (support_partial_degree_add (exists_finite_level_representatives a n) (exists_finite_level_representatives b n))]
  one_mem' c := (germ_one_eventually_eq_one (K := Φ)).mono fun n z => by rw [z, galois_label_degree_one]; exact Nat.zero_le _
  zero_mem' c := representation_of_zero_constraints.mono fun n z => by rw [z, ← map_zero (algebraMap base_field Φ), base_scalar_height_eq_zero]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, finite_representative_neg a] with n x z
    have := product_preserves_vanishing_order (algebraMap base_field Φ (-1)) (exists_finite_level_representatives a n)
    rw [base_scalar_height_eq_zero, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, finite_representative_inv a] with n x z using by rwa [z, adjoin_bound_inv]
theorem lift_iff_eventually_dominates_rank {m : ℕ → ℕ} {u : ℕ → Φ} : exists_congruent_lift_of_small_coordinates Φ u ∈ analytic_bound_of_arithmetic_data m ↔ ∀ c, ∀ᶠ n in root_coroot_span, c * finrank_adjoin_le_card_of_galois_labels base_field (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in root_coroot_span, c * finrank_adjoin_le_card_of_galois_labels base_field (exists_finite_level_representatives (u : Germ root_coroot_span Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((germ_representative_eventually_eq u).mono fun _ h => by rw [h])
theorem root_mem_of_monic {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ root_coroot_span Φ} (h : ∀ i, w i ∈ analytic_bound_of_arithmetic_data m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ analytic_bound_of_arithmetic_data m := fun c => by
  have : exists_congruent_lift_of_small_coordinates Φ (∑ i, exists_finite_level_representatives (w i) * exists_finite_level_representatives u ^ (i : ℕ)) = exists_congruent_lift_of_small_coordinates Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, exists_congruent_lift_of_small_coordinates Φ (exists_finite_level_representatives a) = a from representative_germ_eq, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), germ_one_eventually_eq_one (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : exists_finite_level_representatives (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (E291425.adjoin_degree_le_height (k := base_field) (fun i => exists_finite_level_representatives (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (E291425.height_le_sum_ratio_degrees _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end AlgebraicCoordinates_1.admissible_local_sections.U
