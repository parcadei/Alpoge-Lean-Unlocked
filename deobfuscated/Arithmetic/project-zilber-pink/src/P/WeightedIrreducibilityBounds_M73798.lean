import P.IsHypersurfacePresentation_M18356
import P.EtaleSolutionProductRatio_M42107
import P.PhaseCongruenceAction_M25698

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound DerivationEmbeddingInvariance)
variable {g r : ℕ}

def pp : IntegralLieBracketBasis (g + r) →ₗ[ℤ] IntegralLieBracketBasis g := LinearMap.funLeft ℤ ℤ fun i => spe_100 g r (.inl i)
def ranked_value_space_of_polynomial_relations : IntegralLieBracketBasis (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => spe_100 g r (.inr (.inl j))
def wt : IntegralLieBracketBasis (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => spe_100 g r (.inr (.inr j))
def weighted_idempotent_presentation (g : ℕ) (w : Fin r → ℤ) : IntegralLieBracketBasis (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (spe_100 g r).symm
lemma eq_of_agree_on_eigenspaces {x y : IntegralLieBracketBasis (g + r)} (h1 : pp x = pp y) (h2 : ranked_value_space_of_polynomial_relations x = ranked_value_space_of_polynomial_relations y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (spe_100 g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma projection_embedding_eq_self (a : IntegralLieBracketBasis g) : pp (det_rename_update_eq_update_row a : IntegralLieBracketBasis (g + r)) = a := by ext i; simp [pp, det_rename_update_eq_update_row]
@[simp] lemma presentation_eq_zero (a : IntegralLieBracketBasis g) : ranked_value_space_of_polynomial_relations (det_rename_update_eq_update_row a : IntegralLieBracketBasis (g + r)) = 0 := by ext i; simp [ranked_value_space_of_polynomial_relations, det_rename_update_eq_update_row]
@[simp] lemma weight_extension_eq_zero (a : IntegralLieBracketBasis g) : wt (det_rename_update_eq_update_row a : IntegralLieBracketBasis (g + r)) = 0 := by ext i; simp [wt, det_rename_update_eq_update_row]
@[simp] lemma weighted_idempotent_pp_zero (w : Fin r → ℤ) : pp (weighted_idempotent_presentation g w) = 0 := by ext i; simp [pp, weighted_idempotent_presentation]
@[simp] lemma weighted_presentation_rank_zero (w : Fin r → ℤ) : ranked_value_space_of_polynomial_relations (weighted_idempotent_presentation g w) = 0 := by ext i; simp [ranked_value_space_of_polynomial_relations, weighted_idempotent_presentation]
@[simp] lemma weight_presentation_eq_self (w : Fin r → ℤ) : wt (weighted_idempotent_presentation g w) = w := by ext i; simp [wt, weighted_idempotent_presentation]
lemma low_eq_single (j : Fin r) : low ℤ g j = Pi.single (spe_100 g r (.inr (.inl j))) 1 := rfl
@[simp] lemma exists_polynomial_subspace_bound (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, low_eq_single]
@[simp] lemma lower_weight_zero (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, low_eq_single]
@[simp] lemma lower_projection_eq_single (j : Fin r) : ranked_value_space_of_polynomial_relations (low ℤ g j) = Pi.single j 1 := by ext i; simp [ranked_value_space_of_polynomial_relations, low_eq_single, Pi.single_apply]
lemma update_add_span_eq_add_multiple (a b : IntegralLieBracketBasis g) : (det_rename_update_eq_update_row (a + b) : IntegralLieBracketBasis (g + r)) = det_rename_update_eq_update_row a + det_rename_update_eq_update_row b := eq_of_agree_on_eigenspaces (by simp) (by simp) (by simp)
lemma extend_sub (a b : IntegralLieBracketBasis g) : (det_rename_update_eq_update_row (a - b) : IntegralLieBracketBasis (g + r)) = det_rename_update_eq_update_row a - det_rename_update_eq_update_row b := eq_of_agree_on_eigenspaces (by simp) (by simp) (by simp)
lemma extend_presentation_neg (a : IntegralLieBracketBasis g) : (det_rename_update_eq_update_row (-a) : IntegralLieBracketBasis (g + r)) = -det_rename_update_eq_update_row a := eq_of_agree_on_eigenspaces (by simp) (by simp) (by simp)
lemma presentation_map_zero : (det_rename_update_eq_update_row 0 : IntegralLieBracketBasis (g + r)) = 0 := eq_of_agree_on_eigenspaces (by simp) (by simp) (by simp)
lemma extend_zsmul (k : ℤ) (a : IntegralLieBracketBasis g) : (det_rename_update_eq_update_row (k • a) : IntegralLieBracketBasis (g + r)) = k • det_rename_update_eq_update_row a :=
  eq_of_agree_on_eigenspaces (by rw [map_smul, projection_embedding_eq_self, projection_embedding_eq_self]) (by rw [map_smul, presentation_eq_zero, presentation_eq_zero, smul_zero])
    (by rw [map_smul, weight_extension_eq_zero, weight_extension_eq_zero, smul_zero])
lemma weighted_dot_difference (x y : IntegralLieBracketBasis (g + r)) : map_aeval_eq_zero_of_ker_le x y = map_aeval_eq_zero_of_ker_le (pp x) (pp y) + (wt x ⬝ᵥ ranked_value_space_of_polynomial_relations y - ranked_value_space_of_polynomial_relations x ⬝ᵥ wt y) := by
  rw [germ_span_eq_of_mutual_mem, germ_span_eq_of_mutual_mem, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma linearized_chart_eq_projection (a : IntegralLieBracketBasis g) (y : IntegralLieBracketBasis (g + r)) : map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row a) y = map_aeval_eq_zero_of_ker_le a (pp y) := by simp [weighted_dot_difference]
lemma linearized_chart_reindex (a : IntegralLieBracketBasis g) (y : IntegralLieBracketBasis (g + r)) : map_aeval_eq_zero_of_ker_le y (det_rename_update_eq_update_row a) = map_aeval_eq_zero_of_ker_le (pp y) a := by simp [weighted_dot_difference]

structure WeightedIrreducibilityBounds {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : IntegralLieBracketBasis (g + r) → F) : Prop where
  pure : DerivationEmbeddingInvariance h ζ fun a => u (det_rename_update_eq_update_row a)
  even : ∀ a, u (-a) = u a
  eve_101 : ∀ a n, u (a + (2 * h) • det_rename_update_eq_update_row n) = ζ (4 * h ^ 2 * exists_combined_theta_data n + 2 * h * map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (map_aeval_eq_zero_of_ker_le d a) * u a
  riemann_theta_addition : ∃ s : (power_series_order_ideal g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : power_series_order_ideal g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * map_aeval_eq_zero_of_ker_le y (det_rename_update_eq_update_row (weighted_product_bound e))) *
      (u (a + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) * u (b + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) * u (c + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) * u (d + y + h • det_rename_update_eq_update_row (weighted_product_bound e)))
def polynomial_family_relation {F : Type} [CommRing F] (h : ℤ) (u : IntegralLieBracketBasis (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • det_rename_update_eq_update_row e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F}
lemma analytic_bound_of_valuation_estimates (S : ExtendedEvenThetaRelations h ζ u) : WeightedIrreducibilityBounds h ζ u := by
  refine ⟨S.pure, S.even, S.eve_101, fun a d h1 h2 => ?_, 0, by simpa using S.riemann_theta_addition⟩
  have z : ∀ x y : IntegralLieBracketBasis (g + r), pp x = 0 → wt x = 0 → wt y = 0 → map_aeval_eq_zero_of_ker_le x y = 0 := fun x y a b c => by simp [weighted_dot_difference, a, b, c]
  let H : AddSubgroup (IntegralLieBracketBasis (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (map_aeval_eq_zero_of_ker_le d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩
        refine ⟨by simp [x1, mixed_anticommutator_eq_scaled_delta], by simp [deformed_anticommutator, y2], fun a => ?_⟩
        rw [← add_assoc, h_le_4472, cubic_parameter_bound, linearized_chart_add_right, z y x mixed_anticommutator_eq_scaled_delta y2 deformed_anticommutator, add_zero, chart_pairing_add_left, S.pure.normalized_inverse_data_add_1]; ring
      neg_mem' := by
        rintro x ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩
        refine ⟨by simp [x1], by simp [deformed_anticommutator], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, cubic_parameter_bound, S.even, linearized_chart_neg_right, linearized_chart_neg_left] }
  have e : d = ∑ j, ranked_value_space_of_polynomial_relations d j • low ℤ g j := eq_of_agree_on_eigenspaces
    (by simp only [map_sum, map_smul, exists_polynomial_subspace_bound, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, lower_projection_eq_single]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, lower_weight_zero, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨exists_polynomial_subspace_bound j, lower_weight_zero j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma WeightedIrreducibilityBounds.addition_formula_derivatives (S : WeightedIrreducibilityBounds h ζ u) (a : IntegralLieBracketBasis (g + r)) {d : IntegralLieBracketBasis (g + r)} (n : IntegralLieBracketBasis g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (map_aeval_eq_zero_of_ker_le d a) * u a := by
  have e : a + d = a + (d - (4 * h) • det_rename_update_eq_update_row n) + (2 * h) • det_rename_update_eq_update_row ((2 : ℤ) • n) := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  have p : pp (d - (4 * h) • det_rename_update_eq_update_row n) = 0 := by rw [map_sub, map_smul, projection_embedding_eq_self, h1, sub_self]
  rw [e, S.eve_101, S.low _ _ p (by rw [map_sub, map_smul, weight_extension_eq_zero, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.normalized_inverse_data_add_1,
    combine_theta_smul, linearized_chart_add_right, linearized_chart_eq_projection _ (_ - _), p]
  congr 1
  refine theta_periodic S.pure (2 * exists_combined_theta_data n) ?_
  simp only [extend_zsmul, linearized_chart_sub_left, linearized_chart_zsmul_left, linearized_chart_zero]; ring
lemma WeightedIrreducibilityBounds.map {F' : Type} [CommRing F'] (S : WeightedIrreducibilityBounds h ζ u) (f : F →+* F') : WeightedIrreducibilityBounds h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨map_even_theta_relations S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.eve_101, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.riemann_theta_addition.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma WeightedIrreducibilityBounds.exi_108 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : WeightedIrreducibilityBounds h (fun n => f (ζ n)) fun a => f (u a)) : WeightedIrreducibilityBounds h ζ u :=
  ⟨even_theta_relations_of_injective_map f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.eve_101 a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.riemann_theta_addition.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma WeightedIrreducibilityBounds.smul (S : WeightedIrreducibilityBounds h ζ u) (κ : F) : WeightedIrreducibilityBounds h ζ fun a => κ * u a :=
  ⟨rational_witness_smul S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.eve_101]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.riemann_theta_addition.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma polynomial_family_relation.integral_factor_of_commuting_transform (H : polynomial_family_relation h u) : SiegelGeometry.weighted_degree_sequence_condition.vanishes_on_lifts h fun a => u (det_rename_update_eq_update_row a) := fun a => (H (det_rename_update_eq_update_row a)).imp fun m hm => by
  simpa only [update_add_span_eq_add_multiple, extend_zsmul] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure IsTerm (h : ℤ) (φ ψ : IntegralLieBracketBasis (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  riemann_theta_addition : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : IntegralLieBracketBasis g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • det_rename_update_eq_update_row m) * φ (b + y + h • det_rename_update_eq_update_row m) * φ (c + y + h • det_rename_update_eq_update_row m) * φ (d + y + h • det_rename_update_eq_update_row m)
  le : ∀ a m, φ (a + h • det_rename_update_eq_update_row m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • det_rename_update_eq_update_row m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : IntegralLieBracketBasis (g + r) → Γ}
lemma IsTerm.diagonal_exponent_le_add_one (T : IsTerm h φ ψ) (a b : IntegralLieBracketBasis (g + r)) (m : IntegralLieBracketBasis g) (e : b = a + h • det_rename_update_eq_update_row m) : φ b ≤ ψ a := e ▸ T.le a m
lemma IsTerm.term_le_of_neg_translate (T : IsTerm h φ ψ) (a b : IntegralLieBracketBasis (g + r)) (m : IntegralLieBracketBasis g) (e : b = -(a + h • det_rename_update_eq_update_row m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma IsTerm.eve_101 (T : IsTerm h φ ψ) (a : IntegralLieBracketBasis (g + r)) (n : IntegralLieBracketBasis g) : ψ (a + h • det_rename_update_eq_update_row n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • det_rename_update_eq_update_row n)
    rw [← hm]; exact T.diagonal_exponent_le_add_one _ _ (n + m) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.diagonal_exponent_le_add_one _ _ (m - n) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
lemma IsTerm.exi_106 (T : IsTerm h φ ψ) (a : IntegralLieBracketBasis (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.term_le_of_neg_translate _ _ (-m) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma IsTerm.congr (T : IsTerm h φ ψ) {a b : IntegralLieBracketBasis (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.diagonal_exponent_le_add_one _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma IsTerm.shifted_product_sq_le (T : IsTerm (2 * l) φ ψ) (X Y : IntegralLieBracketBasis (g + r)) (s : IntegralLieBracketBasis g) :
    (ψ (X + l • det_rename_update_eq_update_row s) * ψ (Y + l • det_rename_update_eq_update_row s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • det_rename_update_eq_update_row s)
  obtain ⟨power_growth_estimate_of_le_pow, h2⟩ := T.ex (Y + l • det_rename_update_eq_update_row s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • det_rename_update_eq_update_row s + (2 * l) • det_rename_update_eq_update_row n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • det_rename_update_eq_update_row s + (2 * l) • det_rename_update_eq_update_row power_growth_estimate_of_le_pow := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.riemann_theta_addition p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.diagonal_exponent_le_add_one 0 (p + -p + (2 * l) • det_rename_update_eq_update_row m) m (by module)
  have e2 := T.term_le_of_neg_translate (X - Y) (q + -p + (2 * l) • det_rename_update_eq_update_row m) (n1 - power_growth_estimate_of_le_pow - m) (by rw [hp, hq]; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  have spe_100 := T.term_le_of_neg_translate (X + Y) (-q + -p + (2 * l) • det_rename_update_eq_update_row m) (s + n1 + power_growth_estimate_of_le_pow - m) (by rw [hp, hq]; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  calc _ = ψ (X + l • det_rename_update_eq_update_row s) * ψ (X + l • det_rename_update_eq_update_row s) * ψ (Y + l • det_rename_update_eq_update_row s) * ψ (Y + l • det_rename_update_eq_update_row s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   spe_100
    _ = _ := by ac_rfl
lemma IsTerm.exists_uniform_fixed_space_bounds (T : IsTerm (2 * l) φ ψ) (X Y : IntegralLieBracketBasis (g + r)) :
    ∃ s : IntegralLieBracketBasis g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • det_rename_update_eq_update_row s) * ψ (Y + l • det_rename_update_eq_update_row s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨dot_product_singleton_words, h2⟩ := T.ex (X - Y)
  obtain ⟨ad_cube_apply_eq_ad_apply, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + dot_product_singleton_words + (2 : ℤ) • ad_cube_apply_eq_ad_apply := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.riemann_theta_addition (X + Y + (2 * l) • det_rename_update_eq_update_row m1) (X - Y + (2 * l) • det_rename_update_eq_update_row dot_product_singleton_words) (0 + (2 * l) • det_rename_update_eq_update_row ad_cube_apply_eq_ad_apply)
    (0 + (2 * l) • det_rename_update_eq_update_row ad_cube_apply_eq_ad_apply) (-X - l • det_rename_update_eq_update_row s) (by rw [hs]; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.shifted_product_sq_le X Y s)⟩
  have e1 := T.diagonal_exponent_le_add_one (Y + l • det_rename_update_eq_update_row s) (X + Y + (2 * l) • det_rename_update_eq_update_row m1 + (-X - l • det_rename_update_eq_update_row s) + (2 * l) • det_rename_update_eq_update_row m) (m1 + m - s) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  have e2 := T.term_le_of_neg_translate (Y + l • det_rename_update_eq_update_row s) (X - Y + (2 * l) • det_rename_update_eq_update_row dot_product_singleton_words + (-X - l • det_rename_update_eq_update_row s) + (2 * l) • det_rename_update_eq_update_row m) (-dot_product_singleton_words - m) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  have spe_100 := T.term_le_of_neg_translate (X + l • det_rename_update_eq_update_row s) (0 + (2 * l) • det_rename_update_eq_update_row ad_cube_apply_eq_ad_apply + (-X - l • det_rename_update_eq_update_row s) + (2 * l) • det_rename_update_eq_update_row m) (-ad_cube_apply_eq_ad_apply - m) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  calc _ ≤ ψ (Y + l • det_rename_update_eq_update_row s) * ψ (Y + l • det_rename_update_eq_update_row s) * ψ (X + l • det_rename_update_eq_update_row s) * ψ (X + l • det_rename_update_eq_update_row s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) spe_100) spe_100
    _ = _ := by rw [sq]; ac_rfl

lemma IsTerm.is_unit_of_specialized_block_matrix (T : IsTerm (2 * l) φ ψ) (hl : Odd l) (analytic_at_of_local_condition : 0 < l) (q : IntegralLieBracketBasis (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • det_rename_update_eq_update_row c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • det_rename_update_eq_update_row c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (det_rename_update_eq_update_row a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : IntegralLieBracketBasis (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [presentation_map_zero] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := homogeneous_piece_bound_of_fg (fun a : IntegralLieBracketBasis g × Set.Icc (-l) l => Additive.ofMul (p (det_rename_update_eq_update_row a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => finite_range_of_local_constancy (fun a => Additive.ofMul (p (det_rename_update_eq_update_row a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : det_rename_update_eq_update_row (a + (2 * l) • n) + μ.1 • q = det_rename_update_eq_update_row a + μ.1 • q + (2 * l) • det_rename_update_eq_update_row n := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
        simp only [p, this, T.eve_101]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • det_rename_update_eq_update_row a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.exists_uniform_fixed_space_bounds ((l - k) • det_rename_update_eq_update_row a + (ν + δ) • q) ((-k) • det_rename_update_eq_update_row a + ν • q)
      have e1 : (l - k) • det_rename_update_eq_update_row a + (ν + δ) • q + ((-k) • det_rename_update_eq_update_row a + ν • q) = det_rename_update_eq_update_row a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • det_rename_update_eq_update_row a + (ν + δ) • q - ((-k) • det_rename_update_eq_update_row a + ν • q) = l • det_rename_update_eq_update_row a + δ • q := by module
      have spe_100 : (l - k) • det_rename_update_eq_update_row a + (ν + δ) • q + l • det_rename_update_eq_update_row s = det_rename_update_eq_update_row ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
      have finite_prime_condition_of_max_valuation_diff : (-k) • det_rename_update_eq_update_row a + ν • q + l • det_rename_update_eq_update_row s = det_rename_update_eq_update_row ((-k) • a + l • s) + ν • q := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
      rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩, ⟨(-k) • a + l • s, ν, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩, ?_⟩
      have : p (det_rename_update_eq_update_row a + μ • q) * p (l • det_rename_update_eq_update_row a + δ • q) * p 0 * p 0 =
          (p (det_rename_update_eq_update_row ((l - k) • a + l • s) + (ν + δ) • q) * p (det_rename_update_eq_update_row ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [triple_mul_le_cube, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (det_rename_update_eq_update_row a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (det_rename_update_eq_update_row a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma IsTerm.shift (T : IsTerm (2 * l) φ ψ) (analytic_at_of_local_condition : l ≠ 0) (G : ∀ a, ψ (det_rename_update_eq_update_row a) = 1) (P : IntegralLieBracketBasis (g + r)) (a : IntegralLieBracketBasis g) :
    ψ (P + det_rename_update_eq_update_row a) = ψ P := by
  have z : ψ 0 = 1 := presentation_map_zero (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := valuation_le_of_norm_identity (fun a => ψ (P + det_rename_update_eq_update_row a)) (N := 2 * l) (by omega) fun a n => by
    rw [update_add_span_eq_add_multiple, extend_zsmul, ← add_assoc, T.eve_101]
  have k : ∀ a, ψ (P + det_rename_update_eq_update_row a) = ψ (P + det_rename_update_eq_update_row b) := fun a => by
    have := T.shifted_product_sq_le (P + det_rename_update_eq_update_row b) (det_rename_update_eq_update_row (a - b)) 0
    rw [presentation_map_zero, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + det_rename_update_eq_update_row b + det_rename_update_eq_update_row (a - b) = P + det_rename_update_eq_update_row a by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module, show P + det_rename_update_eq_update_row b - det_rename_update_eq_update_row (a - b) = P + det_rename_update_eq_update_row (b - (a - b)) by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, presentation_map_zero, add_zero]
lemma IsTerm.term_eq_of_weight_eq (T : IsTerm (2 * l) φ ψ) (analytic_at_of_local_condition : l ≠ 0) (G : ∀ a, ψ (det_rename_update_eq_update_row a) = 1) {a b : IntegralLieBracketBasis (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift analytic_at_of_local_condition G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma IsTerm.finite_type_of_open_fiber_point (T : IsTerm (2 * l) φ ψ) (analytic_at_of_local_condition : l ≠ 0) (G : ∀ a, ψ (det_rename_update_eq_update_row a) = 1) : ApproximateQuadraticForm (fun a => eta_100 (ψ a)) 0 := by
  have z : ψ 0 = 1 := presentation_map_zero (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, eta_100 (ψ (P + Q)) + eta_100 (ψ (P - Q)) = eta_100 (ψ P) + eta_100 (ψ P) + eta_100 (ψ Q) + eta_100 (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.exists_uniform_fixed_space_bounds P Q
    rw [← extend_zsmul, T.shift analytic_at_of_local_condition G, T.shift analytic_at_of_local_condition G, z, mul_one, mul_one] at hs
    rw [← val_131 (T.ne _) (T.ne _), hs, matrix_bounds_of_pow (mul_ne_zero (T.ne _) (T.ne _)), val_131 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.exi_106], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma IsTerm.pow (T : IsTerm (2 * l) φ ψ) (analytic_at_of_local_condition : l ≠ 0) (G : ∀ a, ψ (det_rename_update_eq_update_row a) = 1) (P : IntegralLieBracketBasis (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← multiplier_le_cubic (T.ne _) n0, matrix_bounds_of_pow (T.ne P)]; simpa using (T.finite_type_of_open_fiber_point analytic_at_of_local_condition G).mul P n
  · rw [← multiplier_le_cubic n0 (T.ne _), matrix_bounds_of_pow (T.ne P)]; simpa using (T.finite_type_of_open_fiber_point analytic_at_of_local_condition G).exi_106.mul P n
def mem_zero_locus_iff (o : analytic_index_space r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma cast_zero_locus_index (o : analytic_index_space r) (j : Fin r) : (mem_zero_locus_iff o j : ℚ) = exi_110 o j := by
  rcases o with _ | p <;> simp [mem_zero_locus_iff, exi_110]
lemma exists_single_preimage (i : Fin r) : ∃ o, mem_zero_locus_iff o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [mem_zero_locus_iff, Pi.single_apply]⟩
lemma exists_coordinate_sum_of_two_singletons {i i' : Fin r} (h : i ≠ i') : ∃ o, mem_zero_locus_iff o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [mem_zero_locus_iff, Pi.single_apply]
lemma IsTerm.all (T : IsTerm (2 * l) φ ψ) (analytic_at_of_local_condition : l ≠ 0) (G : ∀ a, ψ (det_rename_update_eq_update_row a) = 1) (G' : ∀ o, ψ (weighted_idempotent_presentation g (mem_zero_locus_iff o)) = 1)
    (a : IntegralLieBracketBasis (g + r)) : ψ a = 1 := by
  have Q := T.finite_type_of_open_fiber_point analytic_at_of_local_condition G
  have h1 : ∀ i, eta_100 (ψ (weighted_idempotent_presentation g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := exists_single_preimage i; rw [← e, G', multiplier_one]
  have h2 : ∀ i i', i ≠ i' → eta_100 (ψ (weighted_idempotent_presentation g (Pi.single i 1) + weighted_idempotent_presentation g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := exists_coordinate_sum_of_two_singletons c
    rw [T.term_eq_of_weight_eq analytic_at_of_local_condition G (b := weighted_idempotent_presentation g (mem_zero_locus_iff o)) (by simp [e]), G', multiplier_one]
  rw [T.term_eq_of_weight_eq analytic_at_of_local_condition G (b := ∑ i, wt a i • weighted_idempotent_presentation g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, weight_presentation_eq_self]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← multiplier_le_cubic (T.ne _) one_ne_zero, multiplier_one]
    simpa only [add_zero, smul_zero] using Q.pol_100 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← multiplier_le_cubic one_ne_zero (T.ne _), multiplier_one, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.exi_106.pol_100 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F}
lemma WeightedIrreducibilityBounds.coordinate_field_condition_matrix (S : WeightedIrreducibilityBounds h ζ u) (H : polynomial_family_relation h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, IsTerm h (fun a => v (u a)) ψ := by
  have z := valuation_theta_factor_eq_one v S.pure h0
  choose m hm using fun a => valuation_le_of_norm_identity (fun m => v (u (a + h • det_rename_update_eq_update_row m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • det_rename_update_eq_update_row (m + (2 : ℤ) • n) = a + h • det_rename_update_eq_update_row m + (2 * h) • det_rename_update_eq_update_row n := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
    rw [this, S.eve_101, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • det_rename_update_eq_update_row (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : power_series_order_ideal g → Fin 2 => v (u (a + y + h • det_rename_update_eq_update_row (weighted_product_bound m))) *
      v (u (b + y + h • det_rename_update_eq_update_row (weighted_product_bound m))) * v (u (c + y + h • det_rename_update_eq_update_row (weighted_product_bound m))) * v (u (d + y + h • det_rename_update_eq_update_row (weighted_product_bound m)))
    refine ⟨weighted_product_bound m, ?_⟩
    have := congrArg v (S.riemann_theta_addition.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end is_admissible_matrix.ArithmeticMatrixTheory
