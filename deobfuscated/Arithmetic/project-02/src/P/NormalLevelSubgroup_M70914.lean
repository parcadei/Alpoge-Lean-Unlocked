import P.SquareCornerBounds_M38277

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

def RelatedMatrixImages : Prop := tensor_estimate_principle fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := tensor_estimate_principle fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def polynomial_valuation_condition_1 : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def valued_family_tensor_product : Prop := tensor_estimate_principle fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), valued_family_condition b ν e → valued_family_condition b ν' e' →
    valued_family_condition b (tensor_subspace_seminorm b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def polynomial_valuation_condition_4 : Prop := tensor_estimate_principle fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W' → PeriodPairCorrespondence b (tensor_subspace_seminorm b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', tensor_subspace_seminorm b ν ν' W W' s ≤ 1 → s ∈ sums_1 k (exists_ball_differentiable_scaled_chart ν W) (exists_ball_differentiable_scaled_chart ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', tensor_subspace_seminorm b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def root_valuation_bound_1 : Prop := tensor_estimate_principle fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  TrivialPolynomialReduction L t → ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    is_bounded_subspace ν W → is_bounded_subspace ν' W' → is_bounded_subspace (fun b => tensor_subspace_seminorm b.1 (ν b) (ν' b) W W') (box W W')

def analytic_family_exp_rescaling : Prop := tensor_estimate_principle fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b μ W → PeriodPairCorrespondence b ν' W' → PeriodPairCorrespondence b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ sums_1 k (exists_ball_differentiable_scaled_chart ν W) (exists_ball_differentiable_scaled_chart ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ valued_family_condition b μ f ∧ valued_family_condition b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def pair_of_inter_by_repetition : Prop := tensor_estimate_principle fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  TrivialPolynomialReduction L t → ∀ (τ : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν : ℕ → AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : AbsoluteValueExtensionPoint L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), is_bounded_subspace τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → subspace_norm_bound τ (S 0) α → Isn_100 p →
  (∀ i < n, is_bounded_subspace (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (exists_factor_cyclic_quotient (τ b) (f i) (S i)) ((S i).map (f i))) →
    mul_volume_ball_le_lintegral_of_circle_average p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, weighted_subspace_height (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def directional_derivative_nonneg_criterion : Prop := ∀ (P mem_level_three_of_related la G : ℝ) (j c : ℕ), 0 ≤ mem_level_three_of_related → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * mem_level_three_of_related) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * mem_level_three_of_related

def polynomial_variable_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ exists_computable_phase_bound D i, u ⊗ₜ[k] u' * s ∈ exists_computable_phase_bound (w • D) i ∧ exists_congruent_lift_of_small_coordinates (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * exists_congruent_lift_of_small_coordinates D i s

def complex_coordinate_relation_1 : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def polynomial_valuation_bound_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ SquareCornerBounds b m ξ (b c) n

def coefficient_valuation_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ sums_1 k (SquareCornerBounds b m ξ ρ i) (SquareCornerBounds b m ξ ρ i), s ∈ exists_computable_phase_bound δ i → m (exists_congruent_lift_of_small_coordinates δ i s) ≤ ρ ^ i

def NormalLevelSubgroup : Prop := tower_pairing_criterion fun k F _ _ _ _ _ =>
  (∀ (P : Place_1 k F) n f, f ∈ exists_column_choice_for_det_product P n ↔ P.finrank_le_sum_local_contributions n f) ∧ ∀ E : CartierDivisor k F,
  galois_double_theta_translate k E = (⨅ P, exists_column_choice_for_det_product P (-E P)) ∧ (∀ E', ∀ f ∈ galois_double_theta_translate k E, ∀ f' ∈ galois_double_theta_translate k E', f * f' ∈ galois_double_theta_translate k (E + E')) ∧
  (∀ f : F, {P : Place_1 k F | ¬P.finrank_le_sum_local_contributions (-E P) f}.Finite) ∧ ((prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels → ∃ f ∈ galois_double_theta_translate k E, f ≠ 0) ∧
  (2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels → ∀ P : Place_1 k F, ∃ f ∈ galois_double_theta_translate k E, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f + E P = 0) ∧
  (∀ f ∈ galois_double_theta_translate k E, f ≠ 0 → ∀ T : Finset (Place_1 k F), ∑ P ∈ T, (P.valuation_pow_degree_le_of_total_degree_le f + E P) ≤ E.finrank_adjoin_le_card_of_galois_labels) ∧
  (2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < E.finrank_adjoin_le_card_of_galois_labels → ∀ (P : Place_1 k F) (h : F),
    ∃ f, P.finrank_le_sum_local_contributions (-E P) (f - h) ∧ ∀ P' ≠ P, P'.finrank_le_sum_local_contributions (-E P') f)

def valuation_polynomial_condition_3 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (P : Place_1 k F) (z : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 →
  (∀ (d : Derivation ℤ k k) a, CompatibleReductionLift d a → (∀ e ≤ (1 : ℤ), P.finrank_le_sum_local_contributions e (a z) → ∀ n f, P.finrank_le_sum_local_contributions n f → P.finrank_le_sum_local_contributions (n + e - 1) (a f)) ∧
    (P.finrank_le_sum_local_contributions 0 (a z) → ∀ f, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions 0 (a f)) ∧
    (a z ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (a z) = 0 → ∀ f, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → a f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a f) = P.valuation_pow_degree_le_of_total_degree_le f - 1)) ∧
  ∀ f, P.finrank_le_sum_local_contributions 0 f → (∀ j : ℕ, P.finrank_le_sum_local_contributions 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.finrank_le_sum_local_contributions n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def analytic_set_comparison : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ exists_computable_phase_bound X.D i,
  (∀ (P : Place_1 k F) e e', s ∈ box (exists_column_choice_for_det_product P e) (exists_column_choice_for_det_product P e') → P.finrank_le_sum_local_contributions (e + e' - i * X.K P) (exists_congruent_lift_of_small_coordinates X.D i s)) ∧
  ∀ E E' : CartierDivisor k F, s ∈ box (galois_double_theta_translate k E) (galois_double_theta_translate k E') → exists_congruent_lift_of_small_coordinates X.D i s ∈ galois_double_theta_translate k (E + E' + (i : ℤ) • X.K)

def zmod_finset_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (j : ℕ) (E : CartierDivisor k F), j ^ 2 + 6 * j + 9 < 9 * prime_matrix_condition_of_siegel_geometry k F →
  E.finrank_adjoin_le_card_of_galois_labels = 4 * prime_matrix_condition_of_siegel_geometry k F - 4 → ∃ s ∈ box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D j, s ≠ 0

def coefficient_valuation_bound : Prop := tower_pairing_criterion fun k F _ _ _ _ _ => ∀ (A B : CartierDivisor k F) (M : Submodule k F), M ≤ galois_double_theta_translate k A →
  (∀ P : Place_1 k F, ∃ s ∈ M, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s + A P = 0) → 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < (B - A).finrank_adjoin_le_card_of_galois_labels →
    galois_double_theta_translate k (A + B) ≤ M * galois_double_theta_translate k B

def coefficient_valuation_comparison : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (E : CartierDivisor k F) (i : ℕ) (P : Place_1 k F),
  (i : ℤ) + 2 * prime_matrix_condition_of_siegel_geometry k F ≤ E.finrank_adjoin_le_card_of_galois_labels → ∃ s ∈ box (exists_column_choice_for_det_product P (E P + i * X.K P)) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D i, exists_congruent_lift_of_small_coordinates X.D i s = 1

def root_valuation_comparison : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ prime_matrix_condition_of_siegel_geometry k F →
  (i : ℤ) + 2 * prime_matrix_condition_of_siegel_geometry k F ≤ b * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) → frame_index_condition X a b (i + 1) → Full_1 X (a + 2) b i

def evaluation_valuation_condition_1 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ prime_matrix_condition_of_siegel_geometry k F →
  ∃ c : ℤ, ∀ a ≥ c, frame_index_condition X a b i

def evaluation_valuation_bound_1 : Prop := tower_pairing_criterion fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : Place_1 k F, ∀ d a (a' : Derivation ℤ E E), place_derivation_compatibility y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def quadruple_pair_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : Place_1 k F, ∀ d a (a' : Derivation ℤ E E), place_derivation_compatibility y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def place_transport_fixing_four_places : Prop := tower_pairing_criterion fun k F _ _ _ _ _ => prime_matrix_condition_of_siegel_geometry k F = 1 → ∀ P Q : Place_1 k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.valuation_pow_degree_le_of_total_degree_le (σ f) = Q.valuation_pow_degree_le_of_total_degree_le f) ∧
    ∃ T : Finset (Place_1 k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.valuation_pow_degree_le_of_total_degree_le (σ f) = R.valuation_pow_degree_le_of_total_degree_le f

def support_coeff_mem_filtration : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : Place_1 k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.valuation_pow_degree_le_of_total_degree_le (σ f) = R.valuation_pow_degree_le_of_total_degree_le f) → ∀ s ∈ box (exists_column_choice_for_det_product R e) (exists_column_choice_for_det_product R e') ⊓ exists_computable_phase_bound X.D i,
    R.finrank_le_sum_local_contributions (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def product_valuation_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => prime_matrix_condition_of_siegel_geometry k F = 1 → ∀ (E E' : CartierDivisor k F) (i : ℕ),
  ∀ s ∈ box (galois_double_theta_translate k E) (galois_double_theta_translate k E') ⊓ exists_computable_phase_bound X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels + E'.finrank_adjoin_le_card_of_galois_labels

def NormalizedMomentBounds : Prop := tower_pairing_criterion fun k F _ _ _ _ _ => ∀ (E : CartierDivisor k F) (T : Finset (Place_1 k F)) (M : Place_1 k F → ℕ)
  (u : Place_1 k F → F) (t : Place_1 k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (u P) = E P + 1) →
  2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < E.finrank_adjoin_le_card_of_galois_labels - ∑ P ∈ T, M P →
    ∃ f ∈ galois_double_theta_translate k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction N (f * u P) = t P N

def polynomial_valuation_comparison_1 : Prop := tower_pairing_criterion fun _ _ _ _ _ _ X => Nonempty (FrameFields X)

def level_subgroup_polynomial_valuation_condition : Prop := frame_fields_principle fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.UniformSectionFrameBounds P' P → Q.Y.K P' = X.K P ∧ ¬Q.four_term_relation P' ∧
    ∀ f, P.finrank_le_sum_local_contributions 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.four_term_relation P' → Q.Y.K P' = 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def polynomial_valuation_bound_9 : Prop := frame_fields_principle fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def FinitePlaceAffineData : Prop := frame_fields_principle fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.residue_action_compatible Δ

def place_bound_iff_iterated_deriv_sums_zero : Prop := frame_fields_principle fun _ F _ _ _ _ X Q => ∀ Δ, Q.residue_action_compatible Δ → ∀ n : ℕ,
  (∀ s, s ∈ exists_computable_phase_bound X.D n ↔ Δ.finrank_le_sum_local_contributions n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.finrank_le_sum_local_contributions n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def factor_valuation_condition : Prop := frame_fields_principle fun _ _ _ _ _ _ X Q => ∀ Δ, Q.residue_action_compatible Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  frame_index_condition X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' rel_101 X a b i)

def polynomial_value_valuation_bound : Prop := frame_fields_principle fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def polynomial_valuation_estimate : Prop := frame_fields_principle fun k F _ _ _ _ X Q => ∀ Δ, Q.residue_action_compatible Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < (b - b') * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) - i + i' → Q.IndependentTriple Δ a' b' i' → frame_index_condition X a b i →
    frame_index_condition X (a + a') (b + b') (i + i')

def factor_valuation_bound : Prop := frame_fields_principle fun k F _ _ _ _ X Q => ∀ (E : CartierDivisor k F) (i : ℕ), E.finrank_adjoin_le_card_of_galois_labels ≤ 4 * prime_matrix_condition_of_siegel_geometry k F - 4 →
  ∀ s ∈ box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D i, s ≠ 0 → ∀ P' P, Q.UniformSectionFrameBounds P' P →
    ∃ s' ∈ rel_101 X 12 12 i, s' ≠ 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s') + 12 * X.K P = 0

def evaluation_valuation_comparison : Prop := frame_fields_principle fun k F _ _ _ _ _ Q => ∀ (o y : Place_1 k F) d a a' A, place_derivation_compatibility y d a → Q.FiniteScaleHypotheses a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (galois_double_theta_translate k (.single o m + .single y m')) (galois_double_theta_translate k (.single o m + .single y m')),
    ∃ s' ∈ box (galois_double_theta_translate k (.single o (m + 1) + .single y (m' + 2))) (galois_double_theta_translate k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def has_valuation_pullback_bounds : Prop := frame_fields_principle fun k F _ _ _ _ _ Q => ∀ Δ, Q.residue_action_compatible Δ →
  (∀ a a' A, Q.FiniteScaleHypotheses a a' A → ∀ n f, Δ.finrank_le_sum_local_contributions n f → Δ.finrank_le_sum_local_contributions n (A f)) ∧
  ∀ P', Q.four_term_relation P' → P' ≠ Δ → ∃ y : Place_1 k F, ∀ d a a' A, place_derivation_compatibility y d a → Q.FiniteScaleHypotheses a a' A →
    ∀ f, P'.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → A f ≠ 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le (A f) = P'.valuation_pow_degree_le_of_total_degree_le f - 1

def polynomial_valuation_extension_4 : Prop := frame_fields_principle fun k F _ _ _ _ X Q => (∀ y : Place_1 k F, ∃ d a, place_derivation_compatibility y d a) →
  ∀ Δ, Q.residue_action_compatible Δ → ∀ (o : Place_1 k F) (m : ℤ) (i : ℕ), m ≤ 4 * prime_matrix_condition_of_siegel_geometry k F - 4 →
  ∀ s ∈ box (galois_double_theta_translate k (.single o m)) (galois_double_theta_translate k (.single o m)) ⊓ exists_computable_phase_bound X.D i, s ≠ 0 → ∀ P', Q.four_term_relation P' →
    (0 ≤ P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s) ∧ P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s) ≤ 6 * prime_matrix_condition_of_siegel_geometry k F - 6) ∧
    (∃ s' ∈ rel_101 X 12 12 i, s' ≠ 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s') = P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ rel_101 X 12 12 i, s' ≠ 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s') = 0)

def polynomial_valuation_compatibility_1 : Prop := frame_fields_principle fun k F _ _ _ _ _ Q => (∀ y : Place_1 k F, ∃ d a, place_derivation_compatibility y d a) →
  ∀ Δ, Q.residue_action_compatible Δ → Q.IndependentTriple Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * prime_matrix_condition_of_siegel_geometry k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * prime_matrix_condition_of_siegel_geometry k F ∧ Q.IndependentTriple Δ 12 12 j₀

def polynomial_valuation_control : Prop := tower_pairing_criterion fun k F _ _ _ _ X => (∀ y : Place_1 k F, ∃ d a, place_derivation_compatibility y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * prime_matrix_condition_of_siegel_geometry k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    Full_1 X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def valued_polynomial_criterion : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ sums_1 Ω {q | M.complex_differentiable_iff_antilinear_zero X a v q ≤ 1} {q | M.complex_differentiable_iff_antilinear_zero X a' v q ≤ 1}, s ∈ exists_computable_phase_bound X.D i →
    M.complex_differentiable_iff_antilinear_zero X (a + a' + i) v (exists_congruent_lift_of_small_coordinates X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.complex_differentiable_iff_antilinear_zero X a v (q l) ≤ 1) → (∀ l, M.complex_differentiable_iff_antilinear_zero X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ exists_computable_phase_bound X.D i → ∑ l, M.cusp_norm_bounds X a (q l) v ⊗ₜ[L] M.cusp_norm_bounds X a' (q' l) v ∈ exists_computable_phase_bound (S.X v).D i

def integer_polynomial_pair_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, PeriodPairCorrespondence b (M.complex_differentiable_iff_antilinear_zero X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.complex_differentiable_iff_antilinear_zero X n v (c • q) = b c * M.complex_differentiable_iff_antilinear_zero X n v q) ∧
  (∀ q, M.complex_differentiable_iff_antilinear_zero X n v q ≤ 1 → (M.cusp_norm_bounds X n q v ≠ 0 ↔ M.complex_differentiable_iff_antilinear_zero X n v q = 1)) ∧
  (1 ≤ n → PeriodPairCorrespondence b (frame_valuation X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.complex_differentiable_iff_antilinear_zero X n v q ≤ frame_valuation X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (valued_family_condition b (M.complex_differentiable_iff_antilinear_zero X n v) e → LinearIndependent L fun l => M.cusp_norm_bounds X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.complex_differentiable_iff_antilinear_zero X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.cusp_norm_bounds X n (∑ l, c l • e l) v = ∑ l, c' l • M.cusp_norm_bounds X n (e l) v

def product_valuation_bound : Prop := local_section_principle fun _ Ω _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ tensor_valuation_set X b a a' i, ∀ (c : Ω), ∀ y ∈ exists_ball_differentiable_scaled_chart (frame_valuation X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → exists_congruent_lift_of_small_coordinates X.D i s = c • y → M.cusp_norm_bounds X (a + a' + i) y β.1 ≠ 0 →
  β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.value_direct_sum_ge_log_card β / 2 ≤ eta_100 (b c)

def root_valuation_condition : Prop := local_section_principle fun L _ _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : CartierDivisor L (S.K β.1),
    (E.finrank_adjoin_le_card_of_galois_labels - n : ℝ) * M.value_direct_sum_ge_log_card β ≤ eta_100 μ ∧
      ∀ q ∈ X.R n 0, M.complex_differentiable_iff_antilinear_zero X n β.1 q = 1 → μ * frame_valuation X n b q ≤ 1 → M.cusp_norm_bounds X n q β.1 ∈ galois_double_theta_translate L E

def factor_valuation_comparison : Prop := local_section_principle fun L Ω _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ tensor_valuation_set X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  exists_congruent_lift_of_small_coordinates X.D i s = c • y → M.complex_differentiable_iff_antilinear_zero X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.value_direct_sum_ge_log_card β / 2 ≤ eta_100 (b c)

def product_valuation_comparison : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (n : ℤ) (m : S.monodromy_comparison_condition → ℕ) (t : S.monodromy_comparison_condition → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.level_seven_fiber_relations with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.FilteredRationalSection n 0, ∀ β ∈ S.level_seven_fiber_relations, ∀ N ∈ Finset.Icc 1 (m β), β.2.exists_nonzero_coeff_expansion β.2.exists_bounded_homogeneous_reduction N (y β.1 * S.gen β ^ n) = t β N

def local_coordinates_polynomial_valuation_bound : Prop := local_section_principle fun _ Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ (n : ℤ) (m : S.monodromy_comparison_condition → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → valued_family_condition b (frame_valuation X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.level_seven_fiber_relations with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.monodromy_comparison_condition × ℕ // p.1 ∈ S.level_seven_fiber_relations ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.cusp_norm_bounds X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def admissible_sequence_family : Prop := local_section_principle fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → Full_1 X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), ValuedSpanningFamily X b a a' i e c ∧ local_log_height X b a a' i = ∑ l, eta_100 (b (c l))

def valued_polynomial_condition_3 : Prop := local_section_principle fun _ Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.monodromy_comparison_condition → ℝ), 3 ≤ a → 3 ≤ a' → ValuedSpanningFamily X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.level_seven_fiber_relations with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.level_seven_fiber_relations, (2 * τ β - τ β ^ 2) * M.value_direct_sum_ge_log_card β / 2) * (i * (i - 1) / 2) ≤ ∑ l, eta_100 (b (c l))

def polynomial_valuation_normalization : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → ValuedSpanningFamily X b a a' i e c →
    i * ((4 * i - a - a') * M.value_direct_sum_ge_log_card β / 2) ≤ ∑ l, eta_100 (b (c l))

def polynomial_valuation_restriction : Prop := uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X b => 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ p, frame_valuation_bound_1 L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → Full_1 X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ local_log_height X b a a' i

def absolute_value_sum_dedekind_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ p : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 p →
  (∀ b, frame_valuation_bound_1 L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, Full_1 C.X a a' i) →
  subspace_norm_bound (C.ν a) (C.X.R a 0) α → subspace_norm_bound (C.ν a') (C.X.R a' 0) α' →
    mul_volume_ball_le_lintegral_of_circle_average p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, weighted_subspace_height (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * prime_matrix_condition_of_siegel_geometry Ω F ^ 2 * a * a')

def arithmetic_elimination_condition_1 : Prop := RelatedMatrixImages
def valued_extension_of_common_scaled_family : Prop := Inter
def polynomial_valuation_bound_11 : Prop := polynomial_valuation_condition_1
def coefficient_valuation_bound_1 : Prop := valued_family_tensor_product
def leading_coefficient_valuation_bound : Prop := valued_family_tensor_product → polynomial_valuation_condition_4
def constant_term_valuation_bound : Prop := ValuationNormMeanHypotheses → valued_family_tensor_product → polynomial_valuation_condition_4 → root_valuation_bound_1
def root_valuation_bound : Prop := ValuationNormMeanHypotheses → analytic_family_exp_rescaling
def valued_intermediate_field_of_residue_comparison : Prop := ValuationNormMeanHypotheses → pair_of_inter_by_repetition
def differential_regularity_of_level_hypotheses : Prop := directional_derivative_nonneg_criterion
def evaluation_valuation_bound : Prop := polynomial_variable_condition_1
def polynomial_witness_of_weight_and_ring : Prop := complex_coordinate_relation_1
def derivative_valuation_bound : Prop := polynomial_valuation_bound_2
def discriminant_valuation_bound_1 : Prop := complex_coordinate_relation_1 → coefficient_valuation_condition_1
def resultant_valuation_bound : Prop := Bou_101 → NormalLevelSubgroup
def polynomial_valuation_condition_28 : Prop := Bou_101 → valuation_polynomial_condition_3
def valued_polynomial_condition_7 : Prop := Bou_101 → NormalLevelSubgroup → valuation_polynomial_condition_3 → polynomial_variable_condition_1 → analytic_set_comparison
def residue_set_of_interpolation_and_comparison : Prop := Bou_101 → Inter → analytic_set_comparison → zmod_finset_condition
def polynomial_integrality_condition_1 : Prop := Bou_101 → NormalLevelSubgroup → coefficient_valuation_bound
def integral_root_condition : Prop := Bou_101 → NormalLevelSubgroup → valuation_polynomial_condition_3 → polynomial_variable_condition_1 → coefficient_valuation_comparison
def polynomial_valuation_condition_40 : Prop := Bou_101 → NormalLevelSubgroup → RelatedMatrixImages → Inter → analytic_set_comparison → coefficient_valuation_comparison → root_valuation_comparison
def integral_coefficient_condition_4 : Prop := Bou_101 → NormalLevelSubgroup → RelatedMatrixImages → evaluation_valuation_condition_1
def polynomial_lifting_condition_1 : Prop := Bou_101 → valuation_polynomial_condition_3 → evaluation_valuation_bound_1
def polynomial_degree_bound_15 : Prop := Bou_101 → evaluation_valuation_bound_1 → quadruple_pair_condition
def reduction_degree_condition : Prop := Bou_101 → NormalLevelSubgroup → valuation_polynomial_condition_3 → place_transport_fixing_four_places
def reduction_root_condition : Prop := Bou_101 → NormalLevelSubgroup → valuation_polynomial_condition_3 → polynomial_variable_condition_1 → support_coeff_mem_filtration
def simple_root_condition : Prop := Bou_101 → NormalLevelSubgroup → RelatedMatrixImages → place_transport_fixing_four_places → support_coeff_mem_filtration → product_valuation_condition
def normalized_moments_of_invariant_spans : Prop := Bou_101 → NormalLevelSubgroup → NormalizedMomentBounds
def polynomial_valuation_condition_27 : Prop := Bou_101 → polynomial_valuation_comparison_1
def polynomial_valuation_condition_41 : Prop := Bou_101 → valuation_polynomial_condition_3 → level_subgroup_polynomial_valuation_condition
def root_lifting_condition : Prop := Bou_101 → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9
def polynomial_valuation_condition_17 : Prop := Bou_101 → NormalLevelSubgroup → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → FinitePlaceAffineData
def root_separation_condition : Prop := Bou_101 → valuation_polynomial_condition_3 → level_subgroup_polynomial_valuation_condition → place_bound_iff_iterated_deriv_sums_zero
def polynomial_factor_condition : Prop := Bou_101 → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → place_bound_iff_iterated_deriv_sums_zero → factor_valuation_condition
def valued_polynomial_property : Prop := polynomial_value_valuation_bound
def polynomial_divisibility_condition_1 : Prop := Bou_101 → NormalLevelSubgroup → coefficient_valuation_bound → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → place_bound_iff_iterated_deriv_sums_zero → factor_valuation_condition → polynomial_value_valuation_bound → polynomial_valuation_estimate
def polynomial_congruence_condition : Prop := Bou_101 → NormalLevelSubgroup → RelatedMatrixImages → polynomial_variable_condition_1 → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → factor_valuation_bound
def polynomial_reduction_condition_12 : Prop := Bou_101 → valuation_polynomial_condition_3 → evaluation_valuation_comparison
def polynomial_approximation_condition_8 : Prop := Bou_101 → valuation_polynomial_condition_3 → quadruple_pair_condition → level_subgroup_polynomial_valuation_condition → FinitePlaceAffineData → has_valuation_pullback_bounds
def polynomial_vanishing_condition_14 : Prop := Bou_101 → NormalLevelSubgroup → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → place_bound_iff_iterated_deriv_sums_zero → evaluation_valuation_comparison → has_valuation_pullback_bounds → polynomial_valuation_extension_4
def polynomial_multiplicity_condition_2 : Prop := Bou_101 → zmod_finset_condition → level_subgroup_polynomial_valuation_condition → polynomial_valuation_bound_9 → place_bound_iff_iterated_deriv_sums_zero → factor_valuation_bound → polynomial_valuation_extension_4 → polynomial_valuation_compatibility_1
def valuation_polygon_condition : Prop := polynomial_valuation_comparison_1 → FinitePlaceAffineData → polynomial_valuation_compatibility_1 → evaluation_valuation_condition_1 → polynomial_valuation_estimate → root_valuation_comparison → polynomial_valuation_control
def polynomial_normalization_condition_1 : Prop := GaussSumFactorizationData → DifferentialExactness → polynomial_variable_condition_1 → valued_polynomial_criterion
def polynomial_pair_of_gauss_factorization : Prop := Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → integer_polynomial_pair_condition
def polynomial_valuation_reduction : Prop := Bou_101 → GaussSumFactorizationData → binary_polynomial_rational_region → polynomial_variable_condition_1 → polynomial_valuation_bound_2 → coefficient_valuation_condition_1 → product_valuation_bound
def polynomial_valuation_bound_1 : Prop := Bou_101 → GaussSumFactorizationData → integer_polynomial_pair_condition → root_valuation_condition
def polynomial_specialization_condition_42 : Prop := GaussSumFactorizationData → analytic_family_exp_rescaling → product_valuation_condition → valued_polynomial_criterion → integer_polynomial_pair_condition → root_valuation_condition → factor_valuation_comparison
def polynomial_extension_condition_1 : Prop := Bou_101 → GaussSumFactorizationData → NormalizedMomentBounds → product_valuation_comparison
def valuation_frame_condition_1 : Prop := Bou_101 → GaussSumFactorizationData → polynomial_valuation_condition_1 → integer_polynomial_pair_condition → product_valuation_comparison → local_coordinates_polynomial_valuation_bound
def polynomial_trace_condition : Prop := ValuationNormMeanHypotheses → DifferentialExactness → polynomial_valuation_condition_4 → valued_polynomial_criterion → integer_polynomial_pair_condition → admissible_sequence_family
def polynomial_valuation_criterion_9 : Prop := GaussSumFactorizationData → product_valuation_bound → local_coordinates_polynomial_valuation_bound → valued_polynomial_condition_3
def polynomial_norm_condition : Prop := integer_polynomial_pair_condition → factor_valuation_comparison → local_coordinates_polynomial_valuation_bound → polynomial_valuation_normalization
def valued_polynomial_condition : Prop := GaussSumFactorizationData → admissible_sequence_family → valued_polynomial_condition_3 → polynomial_valuation_normalization → polynomial_valuation_restriction
def dedekind_condition_of_valuation_restriction : Prop :=
  Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → Inter → polynomial_valuation_condition_4 → root_valuation_bound_1 → pair_of_inter_by_repetition → polynomial_valuation_restriction → absolute_value_sum_dedekind_condition
def submodule_group_condition_2 : Prop := binary_polynomial_value_condition → differential_exactness_valuation_condition_1 → Positivity_1 → polynomial_valuation_control → absolute_value_sum_dedekind_condition → directional_derivative_nonneg_criterion → ApproximateInvariantBounds

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
