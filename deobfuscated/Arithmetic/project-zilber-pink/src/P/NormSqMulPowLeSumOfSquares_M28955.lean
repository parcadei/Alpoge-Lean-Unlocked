import P.VanishingOfHomogeneousSaturation_M22660

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def local_congruence_of_intertwining (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem local_congruence_zero : local_congruence_of_intertwining x 0 = 1 := rfl
@[simp] theorem monomial_eval_add (β β' : κ →₀ ℕ) : local_congruence_of_intertwining x (β + β') = local_congruence_of_intertwining x β * local_congruence_of_intertwining x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem monomial_single_eq_pow (k : κ) (e : ℕ) : local_congruence_of_intertwining x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem local_congruence_smul (n : ℕ) (β : κ →₀ ℕ) : local_congruence_of_intertwining x (n • β) = local_congruence_of_intertwining x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, monomial_eval_add, ih, pow_succ]
theorem local_character_sum {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : local_congruence_of_intertwining x (∑ i ∈ s, f i) = ∏ i ∈ s, local_congruence_of_intertwining x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, monomial_eval_add, ih]
theorem monomial_mul_1 (y : κ → ℂ) (β : κ →₀ ℕ) : local_congruence_of_intertwining (fun k => x k * y k) β = local_congruence_of_intertwining x β * local_congruence_of_intertwining y β := by
  simp only [local_congruence_of_intertwining, mul_pow, Finsupp.prod_mul]
theorem monomial_smul (s : ℂ) (β : κ →₀ ℕ) : local_congruence_of_intertwining (s • x) β = s ^ degree β * local_congruence_of_intertwining x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [monomial_eval_add, monomial_eval_add, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem monomial_map_domain {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : local_congruence_of_intertwining x (mapDomain f β) = local_congruence_of_intertwining (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem eval_monomial_eq_coeff_mul (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * local_congruence_of_intertwining x β := eval_monomial
variable {x}
theorem monomial_ne_zero_iff {β : κ →₀ ℕ} : local_congruence_of_intertwining x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem compatible_images_preserve_relation {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : HomogeneousEliminationData x y) :
    HomogeneousEliminationData (compare_compatible_matrix_images α x) (compare_compatible_matrix_images α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ monomial_smul x s (α i)⟩
end

theorem exists_log_in_span {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (frame_residual : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, ex_log_div_two_pi_i (frame_residual o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := exists_dual_coordinate_expansion G w fun a ha => by
    rw [e]
    refine exp_ad_and_neg_eq ?_
    simp only [ex_sum_le_sum, ex_nat_mul_2, hw]
    exact h _ _ fun v wed_100 => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v wed_100))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, determinant_product_equations_add, ← Int.cast_neg, quadratic_exp_invariant_int_shift, mul_one, hw]⟩

def norm_sq_mul_pow_le_sum_of_squares : (is_admissible_complex_matrix g r M →₀ ℕ) →+ (analytic_index_space r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem normalized_inverse_data_single (k : is_admissible_complex_matrix g r M) (e : ℕ) : norm_sq_mul_pow_le_sum_of_squares (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def det_rename_update_eq_update_row (c : analytic_index_space r → FiniteRelationWitnesses g M) : (analytic_index_space r → ℕ) →+ (is_admissible_complex_matrix g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem exponent_eq_sum_single (c : analytic_index_space r → FiniteRelationWitnesses g M) (d : analytic_index_space r → ℕ) : det_rename_update_eq_update_row c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem rename_single_eq_single (c : analytic_index_space r → FiniteRelationWitnesses g M) (o : analytic_index_space r) (e : ℕ) : det_rename_update_eq_update_row c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [exponent_eq_sum_single, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem degree_update_eq (c : analytic_index_space r → FiniteRelationWitnesses g M) (d : analytic_index_space r → ℕ) : norm_sq_mul_pow_le_sum_of_squares (det_rename_update_eq_update_row c d) = d := by
  simp only [exponent_eq_sum_single, map_sum, normalized_inverse_data_single, Finset.univ_sum_single]
theorem monomial_eval_eq_prod (x : is_admissible_complex_matrix g r M → ℂ) (c : analytic_index_space r → FiniteRelationWitnesses g M) (d : analytic_index_space r → ℕ) : local_congruence_of_intertwining x (det_rename_update_eq_update_row c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [exponent_eq_sum_single, local_character_sum, monomial_single_eq_pow]
def wt {R : Type} [CommRing R] (v : analytic_index_space r → R) : (is_admissible_complex_matrix g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (norm_sq_mul_pow_le_sum_of_squares β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem weight_eq_sum_1 {R : Type} [CommRing R] (v : analytic_index_space r → R) (β : is_admissible_complex_matrix g r M →₀ ℕ) : wt v β = ∑ o, (norm_sq_mul_pow_le_sum_of_squares β o : R) * v o := rfl
@[simp] theorem weight_single_3 {R : Type} [CommRing R] (v : analytic_index_space r → R) (k : is_admissible_complex_matrix g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [weight_eq_sum_1, normalized_inverse_data_single, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem differential_height_block_diagonal (v : analytic_index_space r → ℚ) (β : is_admissible_complex_matrix g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [weight_single_3]
theorem differential_height_of_entry_bound (β : is_admissible_complex_matrix g r M →₀ ℕ) : wt (1 : analytic_index_space r → ℚ) β = degree β := by
  rw [← differential_height_block_diagonal]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem monomial_exp_eq_exp_weight (w : analytic_index_space r → ℂ) (β : is_admissible_complex_matrix g r M →₀ ℕ) : local_congruence_of_intertwining (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [ex_zero_2]
  | add a b h h' => rw [monomial_eval_add, h, h', map_add, determinant_product_equations_add]
  | single k e => simp [ex_nat_mul_2]
def cartier_operator_of_perfect_field (S : IteratedIdealBounds r ℚ) (o : analytic_index_space r) : ℚ := exi_110 o ⬝ᵥ S *ᵥ exi_110 o
def configuration_permutation_subgroup (𝔲 : Sub r) : Set (analytic_index_space r → ℚ) := insert 1 (cartier_operator_of_perfect_field '' 𝔲)
theorem exponent_relation_iff {𝔲 : Sub r} {β β' : is_admissible_complex_matrix g r M →₀ ℕ} : monomial_compatibility 𝔲 β β' ↔ ∀ v ∈ configuration_permutation_subgroup 𝔲, wt v β = wt v β' := by
  rw [configuration_permutation_subgroup, Set.forall_mem_insert, Set.forall_mem_image, differential_height_of_entry_bound, differential_height_of_entry_bound, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← differential_height_block_diagonal, ← differential_height_block_diagonal]; rfl)
theorem monomial_compatible_of_eq {𝔲 : Sub r} {β β' : is_admissible_complex_matrix g r M →₀ ℕ} (h : norm_sq_mul_pow_le_sum_of_squares β = norm_sq_mul_pow_le_sum_of_squares β') : monomial_compatibility 𝔲 β β' :=
  exponent_relation_iff.2 fun v _ => by rw [weight_eq_sum_1, weight_eq_sum_1, h]
theorem evaluation_add (S S' : WittCoordinateLift r) (o : analytic_index_space r) : exi_103 (S + S') o = exi_103 S o + exi_103 S' o := by
  rw [exi_103, exi_103, exi_103, add_mulVec, dotProduct_add, add_div]
theorem choose_smul (a : ℂ) (S : WittCoordinateLift r) (o : analytic_index_space r) : exi_103 (a • S) o = a * exi_103 S o := by
  rw [exi_103, exi_103, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem oscillation_eq_half (S : IteratedIdealBounds r ℚ) (o : analytic_index_space r) : exi_103 (S.map Rat.cast) o = cartier_operator_of_perfect_field S o / 2 := by
  simp [exi_103, cartier_operator_of_perfect_field, dotProduct, mulVec]
theorem oscillation_none_eq_zero (S : WittCoordinateLift r) : exi_103 S none = 0 := by simp [exi_103, exi_110, dotProduct]
theorem diagonal_coefficient_eq_half (S : WittCoordinateLift r) (i : Fin r) (h) : exi_103 S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [exi_103, exi_110, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem off_diagonal_coefficient_eq_half_sum (S : WittCoordinateLift r) {i j : Fin r} (n : i ≠ j) (h) :
    exi_103 S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [exi_103, show (fun k => (exi_110 (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [exi_110, a, n]
    · by_cases b : k = j <;> simp [exi_110, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem exists_symmetric_weight_form (w : analytic_index_space r → ℂ) : ∃ S : WittCoordinateLift r, S.IsSymm ∧ ∀ o, w o = w none + exi_103 S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have auxiliary_polynomial_substitution_1 : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, auxiliary_polynomial_substitution_1 i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [oscillation_none_eq_zero, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [diagonal_coefficient_eq_half, of_apply, if_pos rfl, this]; ring
    · rw [off_diagonal_coefficient_eq_half_sum _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, auxiliary_polynomial_substitution_1 i j, this]; ring
theorem symmetric_matrix_zero_of_invariant_zero {S : IteratedIdealBounds r ℚ} (h : S.IsSymm) (e : cartier_operator_of_perfect_field S = 0) : S = 0 := by
  have z : ∀ o, exi_103 (S.map Rat.cast) o = 0 := fun o => by simp [oscillation_eq_half, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [diagonal_coefficient_eq_half] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [off_diagonal_coefficient_eq_half_sum _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def sq_box_card_le_pow (β : is_admissible_complex_matrix g r M →₀ ℕ) : WittCoordinateLift r →ₗ[ℂ] ℂ where
  toFun S := wt (exi_103 S) β
  map_add' S S' := by simp only [weight_eq_sum_1, evaluation_add, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [weight_eq_sum_1, choose_smul, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem rational_weight_eq_half (β : is_admissible_complex_matrix g r M →₀ ℕ) (S : IteratedIdealBounds r ℚ) : sq_box_card_le_pow β (S.map Rat.cast) = (wt (cartier_operator_of_perfect_field S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [weight_eq_sum_1, oscillation_eq_half, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem box_card_independent_of_basis {𝔲 : Sub r} {β β' : is_admissible_complex_matrix g r M →₀ ℕ} (h : monomial_compatibility 𝔲 β β') {S : WittCoordinateLift r} (m : S ∈ extend_matrix_subspace ℂ 𝔲) : sq_box_card_le_pow β S = sq_box_card_le_pow β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [rational_weight_eq_half, rational_weight_eq_half, exponent_relation_iff.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem exists_affine_subspace_representation {𝔲 : Sub r} {w : analytic_index_space r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : analytic_index_space r → ℚ) o => (v o : ℂ)) '' configuration_permutation_subgroup 𝔲)) :
    ∃ a, ∃ S ∈ extend_matrix_subspace ℂ 𝔲, ∀ o, w o = a + exi_103 S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [exi_103]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [choose_smul, oscillation_eq_half]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [exi_103]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', evaluation_add]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, choose_smul, smul_eq_mul]; ring⟩
theorem local_congruence_twist_eq_phase_mul (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm)
    (β : is_admissible_complex_matrix g r M →₀ ℕ) : local_congruence_of_intertwining (co M (T + idempotent_glue_mul g S)) β = ex (sq_box_card_le_pow β S) * local_congruence_of_intertwining (co M T) β := by
  rw [funext ((idempotent_glue_coefficient l evr_100 h hS).2 M), monomial_mul_1, monomial_exp_eq_exp_weight (exi_103 S)]; rfl
theorem mem_product_bottom_iff (l : ComplexMatrixIdentities) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T = {T' | ∃ S ∈ extend_matrix_subspace ℂ 𝔲, T' = T + idempotent_glue_mul g S} := (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem exists_field_endomorphism_of_stable_prime {𝔲 : Sub r} {x : is_admissible_complex_matrix g r M → ℂ} {n : ℕ} {α : Fin n → is_admissible_complex_matrix g r M →₀ ℕ}
    (h : ∀ s : Finset (is_admissible_complex_matrix g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, monomial_compatibility 𝔲 β β') → ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : is_admissible_complex_matrix g r M →₀ ℕ}
    (k : monomial_compatibility 𝔲 β β') : ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), local_congruence_of_intertwining x γ ≠ 0 ∧ ∀ y,
      local_congruence_of_intertwining y β * local_congruence_of_intertwining y γ = ∏ i, compare_compatible_matrix_images α y (j i) ∧ local_congruence_of_intertwining y β' * local_congruence_of_intertwining y γ = ∏ i, compare_compatible_matrix_images α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [monomial_compatible_of_eq rfl, k, exponent_relation_iff.2 fun v h => (exponent_relation_iff.1 k v h).symm, monomial_compatible_of_eq rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', monomial_ne_zero_iff.2 a, fun y => ⟨by rw [← monomial_eval_add, hj, local_character_sum]; rfl, by rw [← monomial_eval_add, hj', local_character_sum]; rfl⟩⟩

end is_admissible_matrix.C
