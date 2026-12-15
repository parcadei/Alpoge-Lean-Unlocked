import P.ExistsRescaledParameterBounds_M99712

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g : ℕ}

theorem sym_apply_comm (v : invariant_forms_submodule g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem succ_above_approximation (v : invariant_forms_submodule g) : (sym v)ᵀ = sym v := by ext i j; exact sym_apply_comm v i j
theorem sym_of_symmetric {X : WittCoordinateLift g} (h : Xᵀ = X) : sym (scalar_tower_polynomial_comparison X) = X := by
  ext i j; simp only [sym, scalar_tower_polynomial_comparison, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem analytic_at_sym_entry (i j : Fin g) (v : invariant_forms_submodule g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset g => ℂ) _).analyticAt v

def has_matrix_derivative_at (v Δ : invariant_forms_submodule g) (f : invariant_forms_submodule g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace has_matrix_derivative_at
variable {v Δ : invariant_forms_submodule g} {f h : invariant_forms_submodule g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : has_matrix_derivative_at v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : has_matrix_derivative_at v Δ f f') (e : f' = h') : has_matrix_derivative_at v Δ f h' := e ▸ a
theorem congr (a : has_matrix_derivative_at v Δ f f') (e : f =ᶠ[𝓝 v] h) : has_matrix_derivative_at v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : has_matrix_derivative_at v Δ f f') (b : has_matrix_derivative_at v Δ h h') : has_matrix_derivative_at v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : has_matrix_derivative_at v Δ f f') (b : has_matrix_derivative_at v Δ h h') : has_matrix_derivative_at v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem pol_100 {ι : Type} (s : Finset ι) {F : ι → invariant_forms_submodule g → ℂ} {F' : ι → ℂ} (a : ∀ i, has_matrix_derivative_at v Δ (F i) (F' i)) :
    has_matrix_derivative_at v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : has_matrix_derivative_at v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    has_matrix_derivative_at v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem hol_100 (a : has_matrix_derivative_at v Δ f f') (b : has_matrix_derivative_at v Δ h h') (n : h v ≠ 0) :
    has_matrix_derivative_at v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end has_matrix_derivative_at
def integral_matrix_polynomial_bound {m n : Type} (v Δ : invariant_forms_submodule g) (F : invariant_forms_submodule g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, has_matrix_derivative_at v Δ (fun u => F u i j) (F' i j)
theorem integral_matrix_polynomial_bound.mul {m n k : Type} [Fintype n] {v Δ : invariant_forms_submodule g} {F : invariant_forms_submodule g → Matrix m n ℂ} {H : invariant_forms_submodule g → Matrix n k ℂ} {F' H'}
    (a : integral_matrix_polynomial_bound v Δ F F') (b : integral_matrix_polynomial_bound v Δ H H') : integral_matrix_polynomial_bound v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (has_matrix_derivative_at.pol_100 _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem integral_matrix_polynomial_bound.const {m n : Type} {v Δ : invariant_forms_submodule g} (A : Matrix m n ℂ) : integral_matrix_polynomial_bound v Δ (fun _ => A) 0 := fun _ _ => has_matrix_derivative_at.const _
theorem integral_matrix_polynomial_bound.auxiliary_polynomial_bounds_pow {v Δ : invariant_forms_submodule g} {A B C D : invariant_forms_submodule g → WittCoordinateLift g} {A' B' C' D'} (a : integral_matrix_polynomial_bound v Δ A A') (b : integral_matrix_polynomial_bound v Δ B B') (c : integral_matrix_polynomial_bound v Δ C C')
    (d : integral_matrix_polynomial_bound v Δ D D') : integral_matrix_polynomial_bound v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem analytic_on_nhd_det {n : Type} [Fintype n] [DecidableEq n] {v : invariant_forms_submodule g} {F : invariant_forms_submodule g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem algebraic_size_matrix_entry {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem integral_matrix_polynomial_bound.exi_104 {v Δ : invariant_forms_submodule g} {B : invariant_forms_submodule g → WittCoordinateLift g} {B'} (b : integral_matrix_polynomial_bound v Δ B B') (n : (B v).det ≠ 0) :
    integral_matrix_polynomial_bound v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := analytic_on_nhd_det fun i j => (b i j).1
  have a : integral_matrix_polynomial_bound v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (analytic_on_nhd_det (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (algebraic_size_matrix_entry (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : WittCoordinateLift g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : WittCoordinateLift g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (has_matrix_derivative_at.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem upper_half_plane_block_relation {τ A B A' B' h E ρ ρ' β : WittCoordinateLift g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : upper_half_plane_relation g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : upper_half_plane_relation g ℂ) + (fromBlocks 1 τ 0 1 : upper_half_plane_relation g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : upper_half_plane_relation g ℂ)) * (fromBlocks A 0 0 B' : upper_half_plane_relation g ℂ) +
      (fromBlocks 1 τ 0 1 : upper_half_plane_relation g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : upper_half_plane_relation g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : upper_half_plane_relation g ℂ) =
    (fromBlocks 1 τ 0 1 : upper_half_plane_relation g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : upper_half_plane_relation g ℂ) * (fromBlocks A 0 0 B' : upper_half_plane_relation g ℂ) *
      (fromBlocks (-ρ) E β ρ' : upper_half_plane_relation g ℂ) := by
  have mul_106 : ∀ X : WittCoordinateLift g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ X : WittCoordinateLift g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure NormalizedMomentBounds (M : ℕ) (μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) : Prop where
  f : AnalyticLinearTransform μ
  derivation_coordinate_eq_sum : ∀ i, PadicComplexValuation (normalized_coordinate_ratio M) 1 fun v => μ (invariant_form_period M v i) v / adjoint_relation_of_local_coordinates M v
  deriv_eq_sub_base_value : ∀ i j, PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => μ (twm_100 M v i j) v / adjoint_relation_of_local_coordinates M v
  tensor_valuation_bound : ∀ i j k, PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => μ (analytic_tensor_entry M v i j k) v / adjoint_relation_of_local_coordinates M v
  coordinate_ratio_bound : ∀ i j k l, PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => μ (invariant_period_coefficient M v i j k l) v / adjoint_relation_of_local_coordinates M v
section
variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition)
include exists_eq_of_mixed_moments
theorem coordinate_correction_bounded (v : invariant_forms_submodule g) (i j : Fin g) : bounded_correction_condition (twm_100 M v i j) :=
  bounded_correction_sub exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (period_bounded_correction exists_eq_of_mixed_moments M v i) (period_bounded_correction exists_eq_of_mixed_moments M v j)) (exp_condition_const exists_eq_of_mixed_moments _)
theorem bounded_analytic_tensor_entry (v : invariant_forms_submodule g) (i j k : Fin g) : bounded_correction_condition (analytic_tensor_entry M v i j k) :=
  have c := fun z i => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments z) (period_bounded_correction exists_eq_of_mixed_moments M v i)
  bounded_correction_sub exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (period_bounded_correction exists_eq_of_mixed_moments M v i) (period_bounded_correction exists_eq_of_mixed_moments M v j)) (period_bounded_correction exists_eq_of_mixed_moments M v k))
    (period_condition_add exists_eq_of_mixed_moments (period_condition_add exists_eq_of_mixed_moments (c _ _) (c _ _)) (c _ _))
theorem bounded_invariant_period_coefficient (v : invariant_forms_submodule g) (i j k l : Fin g) : bounded_correction_condition (invariant_period_coefficient M v i j k l) :=
  have c := fun z i j => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments z) (coordinate_correction_bounded (M := M) exists_eq_of_mixed_moments v i j)
  bounded_correction_sub exists_eq_of_mixed_moments (bounded_correction_sub exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (coordinate_correction_bounded exists_eq_of_mixed_moments v i j) (coordinate_correction_bounded exists_eq_of_mixed_moments v k l))
    (period_condition_add exists_eq_of_mixed_moments (period_condition_add exists_eq_of_mixed_moments (period_condition_add exists_eq_of_mixed_moments (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (exp_condition_const exists_eq_of_mixed_moments _)
theorem normalized_moment_bounds_of_witnesses (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) (hM : RationalMatrixFamilyBounds g M) (c : FiniteRelationWitnesses g M) : NormalizedMomentBounds M (relation_witness_compatible M c) :=
  ⟨analytic_relation_transform exists_eq_of_mixed_moments M c, fun i => PadicComplexValuation.exists_complex_lattice_realization (φ := normalized_coordinate_ratio M) (.inr (.inl (c, i))), fun i j => (tendsto_diagonal_of_uniform g M hM c i j i i).1,
    fun i j k => (tendsto_diagonal_of_uniform g M hM c i j k i).2.1, fun i j k l => (tendsto_diagonal_of_uniform g M hM c i j k l).2.2⟩
theorem normalized_moment_bounds_automorphic_norm (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) (hM : RationalMatrixFamilyBounds g M) (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) : NormalizedMomentBounds M (EvenAutomorphicFunctionConditions M k c) := by
  obtain ⟨z, -, hz⟩ := scaled_ratio_mem_valuation_subring g M k c hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
  have t : ∀ {b} {F : invariant_forms_submodule g → ConjugatePeriodLattice g → ℂ}, (∀ v, bounded_correction_condition (F v)) → (∀ d, PadicComplexValuation (normalized_coordinate_ratio M) b fun v => relation_witness_compatible M d (F v) v / adjoint_relation_of_local_coordinates M v) →
      PadicComplexValuation (normalized_coordinate_ratio M) b fun v => EvenAutomorphicFunctionConditions M k c (F v) v / adjoint_relation_of_local_coordinates M v := fun h1 h2 =>
    (PadicComplexValuation.pol_100 Finset.univ fun d => (h2 d).coeff_mul_sub_extremes_mem (z d)).congr fun v wed_100 => by
      rw [hz _ (h1 v) v (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100), Finset.sum_div]; simp only [mul_div_assoc]
  have J := normalized_moment_bounds_of_witnesses exists_eq_of_mixed_moments tendsto_diagonal_of_uniform hM
  exact ⟨automorphic_norm_analytic exists_eq_of_mixed_moments hM k c, fun i => t (fun v => period_bounded_correction exists_eq_of_mixed_moments M v i) fun d => (J d).derivation_coordinate_eq_sum i,
    fun i j => t (fun v => coordinate_correction_bounded exists_eq_of_mixed_moments v i j) fun d => (J d).deriv_eq_sub_base_value i j,
    fun i j k => t (fun v => bounded_analytic_tensor_entry exists_eq_of_mixed_moments v i j k) fun d => (J d).tensor_valuation_bound i j k,
    fun i j k l => t (fun v => bounded_invariant_period_coefficient exists_eq_of_mixed_moments v i j k l) fun d => (J d).coordinate_ratio_bound i j k l⟩

variable {μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (f : AnalyticLinearTransform μ) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g)
include f wed_100
theorem exists_transform_norm_le {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) (k : Fin g) :
    μ (fun u => F u * invariant_form_period M v k u) v = ∑ j, μ (fun u => F u * u j) v * (transpose_pair_matrix_mul_self M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) _ _ fun j => hasse_deriv_mul exists_eq_of_mixed_moments hF (bounded_correction_coordinate exists_eq_of_mixed_moments j)]
  congr 1; funext u
  simp only [invariant_form_period, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem automorphic_norm_identity_zero (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (i j : Fin g) : EvenAutomorphicFunctionConditions M 0 0 (twm_100 M v i j) v = 0 := by
  have := (automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) Finset.univ ![1 / 4, -1 / 4]
    fun r => mixed_moment_expansion (M := M) exists_eq_of_mixed_moments (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [hermite_norm_vanishes exists_eq_of_mixed_moments eval_sum_smul_basis hM _ wed_100, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, lattice_hermite_polynomial, period_pairing_eq_sum, configuration_relation_of_permutations, twm_100, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, transfer_derivation_symmetric M v i j]; ring
theorem symmetric_coordinate_derivative (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (p : right_index_finset g) {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) :
    has_matrix_derivative_at v (vector_action_mul_apply M p v) (fun u => μ F u / adjoint_relation_of_local_coordinates M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => twm_100 M v q.1 q.2 u * F u) v / adjoint_relation_of_local_coordinates M v)) := by
  have hH := mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100
  have e : ∀ u : ConjugatePeriodLattice g, u ⬝ᵥ sym (vector_action_mul_apply M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * twm_100 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * transfer_derivation_bounds M v q.1 q.2 := fun u => by
    rw [vector_action_mul_apply, sym_of_symmetric (by simp [transpose_mul, succ_above_approximation, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, twm_100, invariant_form_period]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, AnalyticLinearTransform μ → ∀ {F}, bounded_correction_condition F → has_matrix_derivative_at v (vector_action_mul_apply M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => twm_100 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * transfer_derivation_bounds M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.ana_103 F hF v hH, by
      have t := fun q : Fin g × Fin g => hasse_deriv_mul exists_eq_of_mixed_moments (coordinate_correction_bounded (M := M) exists_eq_of_mixed_moments v q.1 q.2) hF
      rw [f.fderiv_eq_quadratic_integral F hF v hH, ← f.pol_100 exists_eq_of_mixed_moments hH _ _ t, ← f.coeff_mul_sub_extremes_mem _ F,
        ← f.add' hH (bounded_correction_sum exists_eq_of_mixed_moments _ fun q => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (t q)) (hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : adjoint_relation_of_local_coordinates M v ≠ 0 := automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0
  refine ((d f hF).hol_100 (d (automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0) (one_satisfies_period_condition exists_eq_of_mixed_moments)) h0).eq ?_
  have z := automorphic_norm_identity_zero exists_eq_of_mixed_moments wed_100 eval_sum_smul_basis hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / adjoint_relation_of_local_coordinates M v - _ * (_ * (_ * (_ * adjoint_relation_of_local_coordinates M v))) / adjoint_relation_of_local_coordinates M v = _
  change _ - _ / adjoint_relation_of_local_coordinates M v * _ / _ = _
  field_simp; ring
end

end PolynomialMatrix_4.P
