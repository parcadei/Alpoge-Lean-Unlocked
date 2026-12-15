module
public import P.ExistsNonzeroWeightedPolynomial_M28689
import P.BoxParametrizationBot_M08473
import P.CoordinateFrobeniusPow_M82888

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_loc_2562 : ι → ℕ} {K : Type} [Field K]

variable (p K dep h_loc_2562) in
def atlas_algebra_map : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep := ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) (exists_universal_support_polynomial p dep K))

variable (p K dep) in
def disjoint_average_norm_dist_bounds : MvPolynomial ι K →ₐ[K] Pol_101 K dep := aeval fun l => (exists_universal_support_polynomial p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem derivative_mem_threshold_ideal {c : ℝ} {Q R : Pol_101 K dep} (h : R ∈ polynomial_threshold_ideal p c Q) (I : Mat_100 dep) : D p K I R ∈ polynomial_threshold_ideal p (c + finrank_adjoin_le_card_of_galois_labels p 1 I) Q :=
  MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight h I

theorem threshold_ideal_le_add {c c' : ℝ} {Q R : Pol_101 K dep} (h : R ∈ polynomial_threshold_ideal p c Q) : polynomial_threshold_ideal p c' R ≤ polynomial_threshold_ideal p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono (by linarith) Q (derivative_mem_threshold_ideal h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem depth_change_variable_eq_prime_power [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) (v : RelationTerm h_loc_2562) :
    atlas_algebra_map p dep h_loc_2562 K (X v) = X (MultivariatePolynomialCoefficients.exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1) := by
  rw [atlas_algebra_map, ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff, ← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.exists_adjoin_lift h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem ghost_component_support_identity (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    disjoint_average_norm_dist_bounds p dep K (X l) = X (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, ← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l)]
  rfl

theorem depth_change_mem_threshold_ideal [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) {c : ℝ} {Q R : Pol_101 K h_loc_2562} (hR : R ∈ polynomial_threshold_ideal p c Q) :
    atlas_algebra_map p dep h_loc_2562 K R ∈ polynomial_threshold_ideal p c (atlas_algebra_map p dep h_loc_2562 K Q) :=
  MultivariatePolynomialCoefficients.map_mem_threshold_ideal (depth_change_variable_eq_prime_power h) hR

theorem depth_change_preserves_polynomial_lift [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) (h0 : ∀ l, 1 ≤ h_loc_2562 l) (f : MvPolynomial ι K) :
    atlas_algebra_map p dep h_loc_2562 K (disjoint_average_norm_dist_bounds p h_loc_2562 K f) = disjoint_average_norm_dist_bounds p dep K f := by
  have : (atlas_algebra_map p dep h_loc_2562 K).comp (disjoint_average_norm_dist_bounds p h_loc_2562 K) = disjoint_average_norm_dist_bounds p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - h_loc_2562 l + (h_loc_2562 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, ghost_component_support_identity h0, map_pow, depth_change_variable_eq_prime_power h, ghost_component_support_identity fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem homogeneous_transform_mem (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    disjoint_average_norm_dist_bounds p dep K f ∈ weighted_polynomial_subspace p dep K 1 δ := by
  refine mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution (ghost_component_support_identity h0) hb
  rw [MultivariatePolynomialCoefficients.scaled_weight_eq_degree h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem exists_supported_weighted_lift [CharP K p] [Infinite K] {y : RelationTerm dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hs : Q ∈ supported K {u : RelationTerm dep | u ≠ y}) :
    ∃ (Q' : Pol_101 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weighted_polynomial_subspace p _ K 1 γ' ∧ γ' ≤ γ ∧
      atlas_algebra_map p dep _ K Q' ∈ polynomial_threshold_ideal p 1 Q := by
  obtain ⟨R, γ', hR, h_loc_19616, hγ', matrix_submodule_condition_23, hRs, hlo_118⟩ := MultivariatePolynomialCoefficients.exists_nonzero_weighted_polynomial_1 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := MultivariatePolynomialCoefficients.frobenius_substitution_bound (depth_change_variable_eq_prime_power hle) h_loc_19616
    (fun b hb w hw => by
      have exists_norm_reduction := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at exists_norm_reduction
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact MultivariatePolynomialCoefficients.mem_supported_compl_singleton_iff.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact MultivariatePolynomialCoefficients.dvd_exponent_of_pderiv_eq_zero (hlo_118 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ matrix_submodule_condition_23⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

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

theorem exists_large_prime_threshold (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_5759.trans_le hN), MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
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

theorem exists_filtered_derivative_representation {c γ δ : ℝ} {Q R : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hR : R ∈ weighted_polynomial_subspace p dep K 1 δ)
    (h : R ∈ polynomial_threshold_ideal p c Q) :
    R ∈ Submodule.span K {x | ∃ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c ∧ ∃ A ∈ weight_filtration_1 p dep K 1 δ, x = D p K I Q * A} := by
  have hc := MultivariatePolynomialCoefficients.exists_bounded_weight_representative (δ := δ) hQ h 1
  rwa [mul_one, MultivariatePolynomialCoefficients.comp_eq_self_of_mem hR] at hc

end Ari_102.Pri_101.PolynomialElimination_2
