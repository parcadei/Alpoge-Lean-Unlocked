import P.IntermediateFieldIntegrality_M98974
import P.ComputableLevelBound_M11137

noncomputable section
namespace w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.E.ValuationOperatorBounds

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem ghost_component_support_identity (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    disjoint_average_norm_dist_bounds p dep K (X l) = X (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, ← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem exists_homogeneous_lift_1 (h1 : ∀ l, dep l = 1) {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ disjoint_average_norm_dist_bounds p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := MultivariatePolynomialCoefficients.exists_preimage_of_support_lift (ghost_component_support_identity (p := p) h0) (R := Q) fun b _ =>
    MultivariatePolynomialCoefficients.exists_scaled_weights_with_log_bound (fun l l' hl => congrArg (fun w : RelationTerm dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have eva_108 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← MultivariatePolynomialCoefficients.scaled_weight_eq_degree (p := p) h0]
    exact mem_weighted_polynomial_subspace_iff.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 eva_108
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, eva_108, fun b hb => ?_, exists_weighted_homogeneous_monic_relation a ha, hh⟩
  exact_mod_cast (exists_weighted_homogeneous_monic_relation b (mem_support_iff.2 hb)).trans (exists_weighted_homogeneous_monic_relation a ha).symm

private theorem exists_atlas_with_reduced_depth [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : Pol_101 K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : Pol_101 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weighted_polynomial_subspace p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ atlas_algebra_map p dep _ K Q' ∈ polynomial_threshold_ideal p 2 Q := by
  let y : RelationTerm dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_loc_11100, hle₁, h_le_6526, hs₁⟩ := exists_nonzero_weighted_polynomial hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := exists_supported_weighted_lift hy hy0 hQ₁ h_loc_11100 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := MultivariatePolynomialCoefficients.weight_nonneg_of_mem_ne_zero hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact threshold_ideal_le_add h_le_6526 hD'

end weighted_product_bound_2

theorem polynomial_action_condition_holds : polynomial_action_condition_1 := by
  unfold polynomial_action_condition_1
  intro S
  induction S with
  | zero =>
    intro N₁
    show homogeneous_witness_in_threshold_ideal 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_5759.trans_le hN), MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [core_size_bound_succ]
    have hκ := ih (pow_mul_pow_mem N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_le_5759.trans_le hN)), MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have exc_100 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := exists_atlas_with_reduced_depth exc_100 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_loc_23187, hS'⟩ := MultivariatePolynomialCoefficients.exists_depth_decrement h0 exc_100 hS
    obtain ⟨h, δ, hh, hδ, h_loc_10344, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_loc_23187 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_loc_10344, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_change_preserves_polynomial_lift hle h_loc_23187 h, h2]
    exact threshold_ideal_le_add hD (depth_change_mem_threshold_ideal hle hb)

theorem auxiliary_condition_holds_4 : auxiliary_condition_10 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_weight_component hP hP0
  have h_le_479 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (adjoint_filtration_le_weight_filtration h1) a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (exponent_vector 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := deriv_mem_joint_filtration h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
