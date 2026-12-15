import P.IterateGrowthBounds_M33989
import P.EtaleSolutionProductRatio_M72690
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.PolynomialRelations.W
open MvPolynomial Set
open UniformBounds_1 (EtaleSolution PairedRepresentationBounds ThetaAdditionLaw ht)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open UniformPoints_1.W (has_normalized_inverse_data E)
theorem normalized_inverse_data_of_le {q s a : ℕ} (h : a ≤ E q s) : has_normalized_inverse_data 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  has_normalized_inverse_data.mul (has_normalized_inverse_data.mul has_normalized_inverse_data.measure_singleton_eq_zero (has_normalized_inverse_data.mono h (by omega))) (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.mul has_normalized_inverse_data.exists_exponential_counting_parameters has_normalized_inverse_data.measure_singleton_eq_zero))
theorem recursive_weight_bound (lie_102 : UniformPoints_1.W.intermediate_field_valuation_extension_property) (mem_of_iterate_smul_relation : UniformPoints_1.W.theta_locus_cardinality_criterion) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (field_bound_of_polynomial_condition : UniformPoints_1.valuation_extension_neighborhood_principle) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.W.valuation_bound_for_powered_evaluation := by
  obtain ⟨c, cc, hc⟩ := lie_102
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => has_normalized_inverse_data.mono (normalized_inverse_data_of_le (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family _ _ _ M entrywise_finite_place_sum x l u x1 top _ rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords m m0 scaled_det_eq_of_mem_span O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D exists_valuation_comparison_family
  beta_reduce
  generalize c s = a at hc ⊢
  have exists_congruent_lift_of_small_coordinates : ∀ {m m' w w' g g'}, PairedRepresentationBounds D m w g → PairedRepresentationBounds D m' w' g' → PairedRepresentationBounds D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, PairedRepresentationBounds D m w g → ∀ n, PairedRepresentationBounds D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using exists_congruent_lift_of_small_coordinates ih p
  obtain ⟨g, symmetric_shear_conjugation, function_subring_on⟩ := integral_field_realization_norm_of_coords m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le scaled_det_eq_of_mem_span.le
  obtain ⟨g', h_loc_15360, h_arg_12897⟩ := integral_field_realization_norm_of_coords m' (by omega)
  have ⟨exi_122, filtration_height_data, v, i, exists_monic_division_degree_bound, _⟩ := pd
  have bounded_complexity_of_uniform_implication := (dvd_of_frequently_pow_dvd k K fg σ O v i exists_monic_division_degree_bound).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have homogeneous_relation_matrix : ∀ {w}, (∀ m g γ, EtaleSolution D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * eval_complexity_bound D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (eval_complexity_bound D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, EtaleSolution D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      map_111 D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w wei_121 iff self_adjoint_lie_projection_option definable_formula_forall_of_reindex low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | eventually_eq_of_equal_invariants
    · rw [pow_zero]
      exact UniformBounds_1.mem_valuation_submodule_iff.1 ht' O bounded_complexity_of_uniform_implication
    have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
      rw [← div_le_one₀ (pos exi_122), ← map_div₀]
      exact (O.valuation_le_one_iff _).2 (filtration_height_data l)
    have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
      ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
    have tm : (g * g' * u ^ (2 * s)) ^ j ∈ ThetaAdditionLaw D ((m + m') * ((2 * s + 1) * j)) := UniformBounds_1.mem_valuation_submodule_iff.2 fun U d => by
      have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      have := gp (exists_congruent_lift_of_small_coordinates (exists_congruent_lift_of_small_coordinates function_subring_on h_arg_12897) (gp exists_witness_of_auxiliary_minor.2.2.1 (2 * s))) j U d
      beta_reduce at this
      rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
    rw [mul_assoc] at ht' ⊢
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => definable_formula_forall_of_reindex.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le entrywise_finite_place_sum))
      _ x _ u b J exists_witness_of_auxiliary_minor definable_formula_forall_of_reindex _ (by positivity) t' ht' _ tm
    replace hp := hp O bounded_complexity_of_uniform_implication.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (self_adjoint_lie_projection_option i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero symmetric_shear_conjugation h_loc_15360) (pow_ne_zero _ exists_witness_of_auxiliary_minor.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s exi_122)) (pow_ne_zero m wei_121)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (h_arg_12897 O bounded_complexity_of_uniform_implication)
    have le_one_sub_inv_mul := (iff _ _ _).1 (exists_witness_of_auxiliary_minor.2.2.1 O bounded_complexity_of_uniform_implication)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 le_one_sub_inv_mul ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' le_one_sub_inv_mul _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ exi_122)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases lie_generators_eq_smul : valuation_subring_tuple_condition k O fun a => x (J a) / x b
  · obtain ⟨wei_121, iff, low⟩ := uniform_points_of_dehomogenization_1 k K fg σ z D exists_valuation_comparison_family O _ bounded_complexity_of_uniform_implication.2 lie_generators_eq_smul
    have st : ∀ e m c g, PairedRepresentationBounds D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (eval_complexity_bound D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
        ∃ g', PairedRepresentationBounds D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
          O.valuation (x b ^ (c + 4 * card σ * e) * (eval_complexity_bound D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
      induction e with
      | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
      | succ e ih =>
        intro m c g p q
        obtain ⟨g', p', q'⟩ := field_bound_of_polynomial_condition k K fg σ z D exists_valuation_comparison_family _ x O b J π m c e g x1 pd lie_generators_eq_smul un p q
        rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
        exact ih _ _ g' p' q'
    refine (key _ wei_121 iff lie_generators_eq_smul.1 (let ⟨_, f, _⟩ := lie_generators_eq_smul.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le entrywise_finite_place_sum))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g function_subring_on h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (homogeneous_relation_matrix iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', exists_gl_of_dyadic_inverse⟩ := go.resolve_left lie_generators_eq_smul
  obtain ⟨low, -, up⟩ := (mem_of_iterate_smul_relation k K fg σ z D exists_valuation_comparison_family _ x top s _ i' x1 rel sub).2 O π exists_gl_of_dyadic_inverse un
  have du := (dvd_of_frequently_pow_dvd k K fg σ O v i exists_monic_division_degree_bound).2.2.2.1 π un
  have iff := fun m g γ => (finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (dvd_of_frequently_pow_dvd k K fg σ O _ i du).2.1
  generalize eval_complexity_bound D (Function.update v i π) = w at iff up
  have wei_121 : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).1
  have frame_residual : (eval_complexity_bound D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) wei_121)).trans_le up).ne'
  refine (key w wei_121 iff (dvd_of_frequently_pow_dvd k K fg σ O _ i' exists_gl_of_dyadic_inverse).2.1 exists_gl_of_dyadic_inverse.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (lie_generators_eq_smul q).elim,
    g * ((x b ^ (2 * card σ) * eval_complexity_bound D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (homogeneous_relation_matrix iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using function_subring_on
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (ValuationBasis.matrix_specialization_of_nonzero_coord exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio aev_100 finite_bound_of_analytic_condition exists_valuation_comparison_family exi_122 (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) frame_residual ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end UniformPoints_1.PolynomialRelations.W
