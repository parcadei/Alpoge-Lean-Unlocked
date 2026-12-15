module
public import P.ExistsNonzeroWeightedPolynomial_M28689
import P.BoxParametrizationBot_M08473
import P.CoordinateFrobeniusPow_M82888

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_loc_2562 : ι → ℕ} {K : Type}
  [Field K]

variable (p K dep h_loc_2562) in
def atlas_algebra_map : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep := ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) (exists_universal_support_polynomial p dep K))

variable (p K dep) in
def disjoint_average_norm_dist_bounds : MvPolynomial ι K →ₐ[K] Pol_101 K dep := aeval fun l => (exists_universal_support_polynomial p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem derivative_mem_threshold_ideal {c : ℝ} {Q R : Pol_101 K dep} (h : R ∈ polynomial_threshold_ideal p c Q) (I : Mat_100 dep) :
    D p K I R ∈ polynomial_threshold_ideal p (c + finrank_adjoin_le_card_of_galois_labels p 1 I) Q :=
  MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight h I

theorem threshold_ideal_le_add {c c' : ℝ} {Q R : Pol_101 K dep} (h : R ∈ polynomial_threshold_ideal p c Q) : polynomial_threshold_ideal p c' R ≤ polynomial_threshold_ideal p (c + c') Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, hx⟩ => hx ▸ MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono (by linarith) Q (derivative_mem_threshold_ideal h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem depth_change_variable_eq_prime_power [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) (v : RelationTerm h_loc_2562) :
    atlas_algebra_map p dep h_loc_2562 K (X v) = X (MultivariatePolynomialCoefficients.exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1) := by
  rw [atlas_algebra_map, ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff]
  exact congrArg (· ^ _) (MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.exists_adjoin_lift h v))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem ghost_component_support_identity (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    disjoint_average_norm_dist_bounds p dep K (X l) = X (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  exact congrArg (· ^ _) (MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l))

theorem depth_change_mem_threshold_ideal [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) {c : ℝ} {Q R : Pol_101 K h_loc_2562}
    (hR : R ∈ polynomial_threshold_ideal p c Q) : atlas_algebra_map p dep h_loc_2562 K R ∈ polynomial_threshold_ideal p c (atlas_algebra_map p dep h_loc_2562 K Q) :=
  MultivariatePolynomialCoefficients.map_mem_threshold_ideal (depth_change_variable_eq_prime_power h) hR

theorem depth_change_preserves_polynomial_lift [CharP K p] (h : ∀ l, h_loc_2562 l ≤ dep l) (h0 : ∀ l, 1 ≤ h_loc_2562 l)
    (f : MvPolynomial ι K) : atlas_algebra_map p dep h_loc_2562 K (disjoint_average_norm_dist_bounds p h_loc_2562 K f) = disjoint_average_norm_dist_bounds p dep K f := by
  show ((atlas_algebra_map p dep h_loc_2562 K).comp (disjoint_average_norm_dist_bounds p h_loc_2562 K)) f = disjoint_average_norm_dist_bounds p dep K f
  refine AlgHom.congr_fun (algHom_ext fun l => ?_) f
  rw [AlgHom.comp_apply, ghost_component_support_identity h0, map_pow, depth_change_variable_eq_prime_power h, ghost_component_support_identity fun l => (h0 l).trans (h l), ← pow_mul,
    ← pow_add]
  congr 2
  exact tsub_add_tsub_cancel (h l) (h0 l)

theorem homogeneous_transform_mem (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    disjoint_average_norm_dist_bounds p dep K f ∈ weighted_polynomial_subspace p dep K 1 δ := by
  rw [mem_weighted_polynomial_subspace_iff]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution (ghost_component_support_identity h0) hb
  rw [MultivariatePolynomialCoefficients.scaled_weight_eq_degree h0, hf (mem_support_iff.1 ha)]

theorem exists_supported_weighted_lift [CharP K p] [Infinite K] {y : RelationTerm dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0) {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ)
    (hs : Q ∈ supported K {u : RelationTerm dep | u ≠ y}) :
    ∃ (Q' : Pol_101 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weighted_polynomial_subspace p _ K 1 γ' ∧
      γ' ≤ γ ∧ atlas_algebra_map p dep _ K Q' ∈ polynomial_threshold_ideal p 1 Q := by
  obtain ⟨R, γ', hR, h_loc_19616, hγ', matrix_submodule_condition_23, hRs, hlo_118⟩ := MultivariatePolynomialCoefficients.exists_nonzero_weighted_polynomial_1 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    rw [Function.update_apply]; split_ifs with hl <;> (try subst hl) <;> omega
  have hwy : ∀ w : RelationTerm dep, w.1.1 = y.1.1 → y.1.2 ≤ w.1.2 → w = y := fun w hl hj =>
    Subtype.ext (Prod.ext hl (by have hw := w.2; rw [hl] at hw; omega))
  obtain ⟨Q', hQ', hQR⟩ := MultivariatePolynomialCoefficients.frobenius_substitution_bound (depth_change_variable_eq_prime_power hle) h_loc_19616
    (fun b hb w hw => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self] at hw
        rw [hwy w hl hw]
        exact MultivariatePolynomialCoefficients.mem_supported_compl_singleton_iff.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        exact absurd w.2 (not_lt.2 hw))
    (fun b hb w => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact MultivariatePolynomialCoefficients.dvd_exponent_of_pderiv_eq_zero (hlo_118 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  exact ⟨Q', γ', fun h0 => hR (hQR.symm.trans (h0 ▸ map_zero _)), hQ', hγ', hQR ▸ matrix_submodule_condition_23⟩

omit [DecidableEq ι] in
private theorem exists_homogeneous_lift_1 (h1 : ∀ l, dep l = 1) {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      disjoint_average_norm_dist_bounds p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  have hbot : ∀ w : RelationTerm dep, MultivariatePolynomialCoefficients.box_parametrization_bot h0 w.1.1 = w := fun w => by
    have hw := w.2
    rw [h1] at hw
    exact Subtype.ext (Prod.ext rfl (show 0 = w.1.2 by omega))
  obtain ⟨h, hh, hs⟩ := MultivariatePolynomialCoefficients.exists_preimage_of_support_lift (ghost_component_support_identity (p := p) h0) (R := Q) fun b _ =>
    MultivariatePolynomialCoefficients.exists_scaled_weights_with_log_bound (fun l l' e => congrArg (fun w : RelationTerm dep => w.1.1) e)
      (fun w hw => (hw ⟨w.1.1, hbot w⟩).elim) fun l => by simp [h1]
  have eva_108 : h ≠ 0 := fun e => hQ (hh.symm.trans (e ▸ map_zero _))
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha =>
    (MultivariatePolynomialCoefficients.scaled_weight_eq_degree (p := p) h0 a).symm.trans (mem_weighted_polynomial_subspace_iff.1 hγ _ (hs a ha))
  obtain ⟨a, ha⟩ := support_nonempty.2 eva_108
  exact ⟨h, _, eva_108, fun b hb => Nat.cast_injective ((exists_weighted_homogeneous_monic_relation b (mem_support_iff.2 hb)).trans
    (exists_weighted_homogeneous_monic_relation a ha).symm), exists_weighted_homogeneous_monic_relation a ha, hh⟩

private theorem exists_atlas_with_reduced_depth [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : Pol_101 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : Pol_101 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weighted_polynomial_subspace p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ atlas_algebra_map p dep _ K Q' ∈ polynomial_threshold_ideal p 2 Q := by
  let y : RelationTerm dep := ⟨(l, dep l - 1), by show dep l - 1 < dep l; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by show dep l - 1 + 1 = dep l; omega
  have hy0 : y.1.2 ≠ 0 := by show dep l - 1 ≠ 0; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_loc_11100, hle₁, h_le_6526, hs₁⟩ :=
    exists_nonzero_weighted_polynomial hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := exists_supported_weighted_lift hy hy0 hQ₁ h_loc_11100 hs₁
  have hsq : (γ + 1) * γ ≤ ((N₁ : ℝ) + 1) * N₁ :=
    mul_le_mul (by linarith) hN (MultivariatePolynomialCoefficients.weight_nonneg_of_mem_ne_zero hQ hγ) (by positivity)
  refine ⟨Q', γ', hQ', hγ', by push_cast; linarith, ?_⟩
  exact (by norm_num : (1 : ℝ) + 1 = 2) ▸ threshold_ideal_le_add h_le_6526 hD'

theorem exists_large_prime_threshold (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hS) l (Finset.mem_univ l)
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, by exact_mod_cast h_le_5759.trans_le hN, MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by norm_num) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_homogeneous_lift_1 h1 hQ hγ
      refine ⟨h, δ, hh, hδ, le_max_of_le_left ?_, MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
      exact_mod_cast h_le_5759.trans_le hN
    push_neg at h1
    obtain ⟨l, hl⟩ := h1
    have exc_100 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      exists_atlas_with_reduced_depth exc_100 hQ hγ hN (lt_of_le_of_lt (le_max_left _ _) hp)
    obtain ⟨hle, h_loc_23187, hS'⟩ := MultivariatePolynomialCoefficients.exists_depth_decrement h0 exc_100 hS
    obtain ⟨h, δ, hh, hδ, h_loc_10344, hb⟩ :=
      hκ p (lt_of_le_of_lt (le_max_right _ _) hp) K ι _ Q' γ' h_loc_23187 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_loc_10344.trans (le_max_right _ _), ?_⟩
    have key := threshold_ideal_le_add hD (depth_change_mem_threshold_ideal hle hb)
    rw [depth_change_preserves_polynomial_lift hle h_loc_23187 h] at key
    convert key using 2; push_cast; ring

theorem exists_filtered_derivative_representation {c γ δ : ℝ} {Q R : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hR : R ∈ weighted_polynomial_subspace p dep K 1 δ)
    (h : R ∈ polynomial_threshold_ideal p c Q) :
    R ∈ Submodule.span K
      {x | ∃ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c ∧ ∃ A ∈ weight_filtration_1 p dep K 1 δ, x = D p K I Q * A} := by
  simpa only [mul_one, MultivariatePolynomialCoefficients.comp_eq_self_of_mem hR] using MultivariatePolynomialCoefficients.exists_bounded_weight_representative (δ := δ) hQ h 1

end Ari_102.Pri_101.PolynomialElimination_2
