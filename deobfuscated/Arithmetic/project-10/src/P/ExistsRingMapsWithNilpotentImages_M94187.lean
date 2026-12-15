module
public import P.ExistsNormalizedGenericPoint_M78054

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.PolynomialLogSize
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition PrimePolynomialFamily

variable {α β σ φ : Type} {κ : ℕ}

def padic_complex_valuation_partial_deriv (β σ : Type) (κ : ℕ) (a : α) : FilteredNilpotentSystem α β σ κ := .inl (.inl a)
def first_factor_relation_of_product (j : Fin 3) : FilteredNilpotentSystem α β σ κ := .inr (.inl j)
def hom_200 (b : polynomial_variable_index_1 σ κ) : FilteredNilpotentSystem α β σ κ := .inr (.inr (.inl b))
def exists_ring_maps_with_nilpotent_images (b i : polynomial_variable_index_1 σ κ) : FilteredNilpotentSystem α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def lie_projection_bound_mono (b i : polynomial_variable_index_1 σ κ) : FilteredNilpotentSystem α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def cubic_splitting_height_estimate (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    CanonicalAnticommutationRelations β σ κ → MvPolynomial (FilteredNilpotentSystem α β σ κ) ℤ
  | .inl w => rename (padic_complex_valuation_partial_deriv β σ κ) den * X (.inl (.inr w)) - rename (padic_complex_valuation_partial_deriv β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (first_factor_relation_of_product 0) - rename (padic_complex_valuation_partial_deriv β σ κ) den else X (first_factor_relation_of_product 2) - (1 + X (first_factor_relation_of_product 1) * X (first_factor_relation_of_product 0) ^ E)
  | .inr (.inr (b, i)) => X (lie_projection_bound_mono b i) - (X (hom_200 b) * rename (padic_complex_valuation_partial_deriv β σ κ ∘ e) (monomial i.1 1) + X (first_factor_relation_of_product 2) * X (exists_ring_maps_with_nilpotent_images b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def padic_polynomial_hom (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n ι :=
  (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem padic_matrix_polynomial_transform {ι : Type} (F : MvPolynomial ι ℤ) :
    padic_polynomial_hom p n ι F = disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem padic_variable_transform {ι : Type} (l : ι) : padic_polynomial_hom p n ι (X l) = integral_model_variable p (PrimeLocalAnalysis.padic_matrix_set_transform p) n l := by
  rw [padic_matrix_polynomial_transform, map_X, disjoint_average_norm_dist_bounds, aeval_X, integral_model_variable]

theorem padic_support_coefficient_identity {ι : Type} (F : MvPolynomial ι ℤ) : padic_polynomial_hom p n ι F = aeval (integral_model_variable p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) F := by
  have : padic_polynomial_hom p n ι = (aeval (integral_model_variable p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [padic_variable_transform]
  exact DFunLike.congr_fun this F

theorem mem_weight_filtration_of_le_5 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_filtration_1 p (fun _ : ι => n) K ω x ≤ weight_filtration_1 p (fun _ : ι => n) K ω y := fun _ hA => mem_filtration_of_le hA h

theorem associated_submodule_mono_1 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : WittCoordinateLift p κ' (AnalyticCoordinateData K n ι)) :
    associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := Submodule.map_mono (inf_le_inf_left _ (mem_weight_filtration_of_le_5 (Nat.cast_le.2 h)))

theorem mem_weight_filtration_of_rescaling {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : AnalyticCoordinateData K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ weight_filtration_1 p _ K 1 c) : A ∈ weight_filtration_1 p _ K τ (t₀ * c) := by
  refine mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h a ha) h₀)
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem homogeneous_eq_sum_coeff_smul_monomial [Fintype (polynomial_variable_index_1 σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : polynomial_variable_index_1 σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem monic_plane_model_of_truncate_eq {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : MonicPlaneModel n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem padic_sum_coordinate_data (hB : negligible_height_homogeneous_relation) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    sum_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := β) (up p den) = padic_polynomial_hom p n _ (rename .inl den) := by
  rw [padic_matrix_polynomial_transform, (hB p _ _ n hn).1, sum_coordinate_data, witt_eval_lift, aeval_rename]
  rfl

theorem growth_duality_polynomial_estimate (hT : GrowthDualityHypotheses) (h3 : null_membership_of_filtered_product_conditions) (hB : negligible_height_homogeneous_relation) [Fintype α] [Fintype β] [Fintype (polynomial_variable_index_1 σ κ)]
    (hn : 0 < n) {k a t E k' weighted_coefficient_identity_1 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (α ⊕ β)}
    {𝒳 : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (α ⊕ β))}
    (out : FilteredCoordinateSubspace p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : FilteredNilpotentSystem α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (h_loc_18427 : 0 ≤ γ₀)
    (hP : P ∈ weight_filtration_1 p _ _ (τ ∘ .inl) γ₀) (symmetric_shear_conjugation : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (lie_projection_bound_mono b i) ≤ γ 2) (det_ne_zero_1 : 2 * (k' + k * E + κ + 1) + 2 ≤ weighted_coefficient_identity_1) :
    ∃ h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : polynomial_variable_index_1 σ κ, h.coeff i.1 • padic_polynomial_hom p n _ (X (lie_projection_bound_mono b i)) ∈
        null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n weighted_coefficient_identity_1 (fun i => aeval (exists_universal_support_polynomial p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (cubic_splitting_height_estimate κ den num e E i)) τ γ
          (exists_finsupp_finite_place_exponents (padic_polynomial_hom p n _ (X (first_factor_relation_of_product 2))) fun f => padic_polynomial_hom p n _ (X (padic_complex_valuation_partial_deriv β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, h_loc_8750, -⟩ := hT p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
  obtain ⟨pd, -, -, pb, exists_factorial_unit_bound⟩ := h_loc_8750 (Sum.inl : α ⊕ β → FilteredNilpotentSystem α β σ κ) Sum.inl_injective
  obtain ⟨evr_100, blm_100, def_100, -⟩ := hB p (PrimeLocalAnalysis.padic_matrix_set_transform p) (FilteredNilpotentSystem α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : α ⊕ β → FilteredNilpotentSystem α β σ κ) with hπ
  set r : WittCoordinateLift p (CanonicalAnticommutationRelations β σ κ) (AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (FilteredNilpotentSystem α β σ κ)) :=
    fun i => aeval (exists_universal_support_polynomial p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (cubic_splitting_height_estimate κ den num e E i) with hr
  set trace_ad_mul_ad_eq_dot_product := k' + k * E + κ + 1 with h_mem_1543
  have transfer_of_algebraic_independent_images : (k' : ℝ) ≤ trace_ad_mul_ad_eq_dot_product := Nat.cast_le.2 (by omega)
  have h_mem_1602 : ∀ i, padic_polynomial_hom p n _ (cubic_splitting_height_estimate κ den num e E i) ∈ associated_submodule_2 p _ n trace_ad_mul_ad_eq_dot_product r := fun i => by
    rw [padic_matrix_polynomial_transform, evr_100]
    exact blm_100 _ r trace_ad_mul_ad_eq_dot_product i (by omega)
  have h_loc_14364 : ∀ F, π (padic_polynomial_hom p n _ F) = padic_polynomial_hom p n _ (rename .inl F) := fun F => by
    rw [padic_matrix_polynomial_transform, pb, padic_matrix_polynomial_transform, map_rename]
  have h_loc_17093 : π (sum_coordinate_data p _ n (up p den)) = padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ) den) := by
    rw [padic_sum_coordinate_data hB hn, h_loc_14364, rename_rename]
    rfl
  have eval_smul_1 : ∀ l, π (left_coordinate_data p _ n l) = padic_polynomial_hom p n _ (X (padic_complex_valuation_partial_deriv β σ κ l)) := fun l => by
    have : left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := β) l = padic_polynomial_hom p n _ (X (.inl l)) := (padic_variable_transform _).symm
    rw [this, h_loc_14364, rename_X]
    rfl
  have h_mem_2133 : ∀ {A}, A ∈ weight_filtration_1 p _ _ 1 k' → π A ∈ weight_filtration_1 p _ _ 1 trace_ad_mul_ad_eq_dot_product := fun hA => mem_filtration_of_le (pd 1 _ _ hA) transfer_of_algebraic_independent_images
  have h_loc_18185 : (associated_submodule_2 p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ associated_submodule_2 p _ n trace_ad_mul_ad_eq_dot_product r := by
    refine (exists_factorial_unit_bound Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (associated_submodule_mono_1 (by omega) r)
    refine monic_plane_model_of_truncate_eq ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (exists_universal_support_polynomial p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) =
        WittVector.truncate n (exists_universal_support_polynomial p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l : FilteredNilpotentSystem α β σ κ)) := fun l =>
      truncate_eval_universal_witt (dep := fun _ => n) (fun s => exists_universal_support_polynomial p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl s : FilteredNilpotentSystem α β σ κ)) l
    simp only [hr, rel, cubic_splitting_height_estimate, witt_eval_lift, map_sub, map_mul, aeval_X, aeval_rename, map_aeval_int, tr]
    rfl
  have h_loc_7873 : ∀ {N : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) _} {N' : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) _} {A}, A ∈ N * weight_filtration_1 p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * weight_filtration_1 p _ _ 1 trace_ad_mul_ad_eq_dot_product := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact h_mem_2133 hx
  have h_mem_2494 : ∀ l, padic_polynomial_hom p n (FilteredNilpotentSystem α β σ κ) (X l) ∈ weight_filtration_1 p _ _ 1 1 := fun l => padic_variable_transform (p := p) (n := n) l ▸ generator_mem_weight_filtration_2 hn l
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_mem_1376 : padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ) den) ∈ weight_filtration_1 p _ _ 1 k := by
    rw [padic_support_coefficient_identity]
    exact aeval_mem_weight_filtration hn ((totalDegree_rename_le _ _).trans hden)
  have h_loc_16210 : π (disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : polynomial_variable_index_1 σ κ, h.coeff i.1 • padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [homogeneous_eq_sum_coeff_smul_monomial hh]
    simp only [map_sum, map_smul, padic_matrix_polynomial_transform, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n trace_ad_mul_ad_eq_dot_product weighted_coefficient_identity_1 r τ γ _ (padic_polynomial_hom p n _ (X (first_factor_relation_of_product 1)))
    (padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ) den) ^ E) (π (disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (padic_polynomial_hom p n _ (X (hom_200 b))) (∑ i : polynomial_variable_index_1 σ κ, h.coeff i.1 • padic_polynomial_hom p n _ (X (exists_ring_maps_with_nilpotent_images b i))) _ _ (𝒳.map π.toLinearMap) det_ne_zero_1
    (by omega) ?_ (h_mem_2494 _) ?_ (h_mem_2494 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have tendsto_inv_pow_at_top_zero := h_mem_1602 (.inr (.inl 0))
    have r1 := h_mem_1602 (.inr (.inl 1))
    simp only [cubic_splitting_height_estimate, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at tendsto_inv_pow_at_top_zero r1
    have exists_iterate_stable_prime_subset := (Commute.all (padic_polynomial_hom p n (FilteredNilpotentSystem α β σ κ) (X (first_factor_relation_of_product 0))) (padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ) den))).geom_sum₂_mul E
    have hS : padic_polynomial_hom p n (FilteredNilpotentSystem α β σ κ) (X (first_factor_relation_of_product 1)) * ∑ i ∈ Finset.range E, padic_polynomial_hom p n _ (X (first_factor_relation_of_product 0)) ^ i *
        padic_polynomial_hom p n _ (rename (padic_complex_valuation_partial_deriv β σ κ) den) ^ (E - 1 - i) ∈ weight_filtration_1 p _ _ 1 trace_ad_mul_ad_eq_dot_product := by
      refine mem_filtration_of_le (mul_mem_weight_filtration_add_2 (h_mem_2494 _) (Submodule.sum_mem _ fun i hi => mem_filtration_of_le (y := (k * E : ℕ))
        (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (mem_filtration_of_le (h_mem_2494 _) shifted_commutator_sandwich_eq_zero) i) (pow_mem_weight_filtration_4 h_mem_1376 _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ trace_ad_mul_ad_eq_dot_product))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (FilteredNilpotentSystem α β σ κ)) ∈ weight_filtration_1 p _ _ 1 trace_ad_mul_ad_eq_dot_product :=
      mem_filtration_of_le (by simpa using pow_mem_weight_filtration_4 (h_mem_2494 (first_factor_relation_of_product 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul tendsto_inv_pow_at_top_zero hS) using 1
    linear_combination (-padic_polynomial_hom p n (FilteredNilpotentSystem α β σ κ) (X (first_factor_relation_of_product 1))) * exists_iterate_stable_prime_subset
  · exact mem_filtration_of_le (pow_mem_weight_filtration_4 h_mem_1376 E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ trace_ad_mul_ad_eq_dot_product))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_mem_2494 _)
  · rw [h_loc_16210]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [padic_support_coefficient_identity]
    refine aeval_mem_weight_filtration hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_mem_2494 _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := def_100 (X (lie_projection_bound_mono b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [padic_matrix_polynomial_transform, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => h_mem_2133 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ h_loc_18427 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, submodule_independence, finite_module_eq⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - padic_polynomial_hom p n _ (X (padic_complex_valuation_partial_deriv β σ κ (u f))) ^ a * π B = π (x - left_coordinate_data p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, eval_smul_1]
      rfl
    have d1 := sub_mem (out.deg hx) submodule_independence
    refine ⟨π B, h_mem_2133 hB1, e1 ▸ h_mem_2133 d1, e1 ▸ symmetric_shear_conjugation ▸ pd τ _ _ (mem_weight_filtration_of_rescaling (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← h_loc_17093, ← map_pow, ← map_mul]
    exact h_loc_7873 finite_module_eq h_loc_18185
  · rw [← h_loc_17093, ← map_pow, ← map_mul]
    exact h_loc_7873 htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left h_loc_18185 _))
  · rw [h_loc_16210, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (h_mem_1602 (.inr (.inr (b, i))))
    simpa only [cubic_splitting_height_estimate, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.PolynomialLogSize
