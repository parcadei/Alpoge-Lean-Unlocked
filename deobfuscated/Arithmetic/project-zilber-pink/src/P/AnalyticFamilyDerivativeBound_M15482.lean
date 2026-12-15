import P.ExistsAnalyticInverseAdd_M75429
import P.ExistsRingMapsWithNilpotentImages_M58304

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g : ℕ}

theorem analytic_family_derivative_bound {ν : Type} [Fintype ν] {φ : ν → invariant_forms_submodule g → ℂ} {b b' : ℕ} {X : invariant_forms_submodule g → invariant_forms_submodule g} {f : invariant_forms_submodule g → ℂ} (op : IsOpen (ReductionCompatible g))
    (ana_103 : ∀ a, AnalyticOnNhd ℂ (φ a) (ReductionCompatible g)) (hX : ∀ a, PadicComplexValuation φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : PadicComplexValuation φ b f) :
    AnalyticOnNhd ℂ f (ReductionCompatible g) ∧ PadicComplexValuation φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ ReductionCompatible g, has_matrix_derivative_at v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v wed_100
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using has_matrix_derivative_at.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨ana_103 a v wed_100, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v wed_100 => (k P v wed_100).congr (h := f) (mem_of_superset (op.mem_nhds wed_100) fun u hu => (h2 u hu).symm)
  refine ⟨fun v wed_100 => (k' v wed_100).1, (PadicComplexValuation.pol_100 Finset.univ fun a => PadicComplexValuation.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v wed_100 => (k' v wed_100).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem analytic_polynomial_identity : number_field_bound_of_analytic_polynomial_bound := by
  intro exists_eq_of_mixed_moments eval_sum_smul_basis aev_100 alg g M b g_of_lefschetz_and_symmetric_operators
  classical
  have hM : RationalMatrixFamilyBounds g M := ⟨g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩
  obtain ⟨e1, e2, spe_100⟩ := eval_sum_smul_basis g M hM
  obtain ⟨ana_103, d⟩ := aev_100 g M hM
  have op : IsOpen (ReductionCompatible g) := (exists_eq_of_mixed_moments g).2.2.2.2.1
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  have gb := g_of_lefschetz_and_symmetric_operators.standard_growth_le
  set N := Fintype.card (right_index_finset g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_le_2509 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ exists_ring_maps_with_nilpotent_images 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (refinement_mono_left (show 2 ≤ 3 by norm_num) (g + 8)).trans (g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have def_100 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (valuation_comparison_of_relations definable_vector_combination (((Le.measure_singleton_eq_zero le_rfl).mul Le.exists_exponential_counting_parameters).hei_100 h))
  have exi_122 : 65536 ≤ b := definable_vector_combination
  let φ : Option (is_compatible_lie_extension g M) → invariant_forms_submodule g → ℂ := fun o => o.elim (fun v => (invariant_form_matrix M v).det⁻¹) (normalized_coordinate_ratio M)
  have weighted_product_pos_and_bound : ∀ {k f}, PadicComplexValuation (normalized_coordinate_ratio M) k f → PadicComplexValuation φ k f := fun h => h.rename some fun _ => rfl
  have pd : PadicComplexValuation (normalized_coordinate_ratio M) (N * 200) fun v => (invariant_form_matrix M v).det := PadicComplexValuation.det fun p k => (d p).2.1 k
  have measure_element : ∀ v ∈ ReductionCompatible g, (invariant_form_matrix M v).det ≠ 0 := fun v wed_100 => (spe_100 v wed_100).2.2.1
  have differential_lie_comparison_reindex : ∀ k p, PadicComplexValuation φ (1 + N * 200) fun v => (invariant_form_matrix M v)⁻¹ k p := fun k p =>
    ((PadicComplexValuation.exists_complex_lattice_realization (φ := φ) none).mul (weighted_product_pos_and_bound (PadicComplexValuation.det (A := fun v => (invariant_form_matrix M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [PadicComplexValuation.const _, (d i).2.1 j]))).congr fun v _ => algebraic_size_matrix_entry _ k p
  let δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g := fun k v => ∑ p, (invariant_form_matrix M v)⁻¹ k p • vector_action_mul_apply M p v
  have fd : ∀ (f : invariant_forms_submodule g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (invariant_form_matrix M v)⁻¹ k p * fderiv ℂ f v (vector_action_mul_apply M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_family_derivative_bound (X := 0) (b' := 0) op ana_103 (fun a => (PadicComplexValuation.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_arg_7639 h_mem_2487 using fun p => (d p).2.2
  refine ⟨Option (is_compatible_lie_extension g M), inferInstance, φ, exists_bounded_degree_map M, δ, configuration_permutation_subgroup M, fun v => (adjoint_relation_of_local_coordinates M v)⁻¹, ?_, ?_, e1, fun k v wed_100 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (invariant_form_matrix M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v wed_100 i j => ?_⟩, fun v wed_100 => ?_,
    fun i j v wed_100 => ?_, ?_, fun c => ⟨some (.inl c), fun v wed_100 => ⟨inv_ne_zero (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact g_of_lefschetz_and_symmetric_operators.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (valuation_comparison_of_relations definable_vector_combination ?_)
    repeat' first | exact Le.measure_singleton_eq_zero hm | exact Le.measure_singleton_eq_zero gb | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v wed_100 => (ad v wed_100).fun_inv (measure_element v wed_100), ana_103 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (measure_element v wed_100).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, PadicComplexValuation φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (vector_action_mul_apply M p v) := fun p => by
      rcases a with _ | a
      · refine (((weighted_product_pos_and_bound (analytic_family_derivative_bound op ana_103 (d p).1 pd).2).mul ((PadicComplexValuation.exists_complex_lattice_realization none).mul (PadicComplexValuation.exists_complex_lattice_realization none))).exi_106).congr fun v wed_100 => ?_
        exact (has_matrix_derivative_at.comp ⟨ad v wed_100, rfl⟩ (analyticAt_inv (measure_element v wed_100)) (hasDerivAt_inv (measure_element v wed_100))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (weighted_product_pos_and_bound ((d p).1 a)).mono (by omega)
    exact ((PadicComplexValuation.pol_100 Finset.univ fun p => (differential_lie_comparison_reindex k p).mul (this p)).mono (def_100 (by omega))).congr fun v _ => fd _ k v
  · exact ((PadicComplexValuation.pol_100 Finset.univ fun p => (differential_lie_comparison_reindex k p).mul (weighted_product_pos_and_bound (h_arg_7639 p i j))).mono (def_100 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [h_mem_2487 p v wed_100, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have power_bounds_of_rank_le := (spe_100 v wed_100).2.1
    have h2 := mul_nonsing_inv _ power_bounds_of_rank_le.isUnit
    have h3 : (transpose_pair_matrix_mul_self M v)⁻¹ᵀ * (transpose_pair_matrix_mul_self M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (local_number_field_estimate M v)ᵀ = local_number_field_estimate M v := by ext i j; simp [local_number_field_estimate, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, succ_above_approximation]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [configuration_permutation_subgroup, fromBlocks_multiply]
    · simpa [configuration_permutation_subgroup, fromBlocks_multiply] using power_bounds_of_rank_le
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := e2 i j v wed_100
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast def_100 (a := 4) (by omega)
    exact ⟨shifted_commutator_sandwich_eq_zero, mul_106.trans this, fun Δ => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := alg g M b g_of_lefschetz_and_symmetric_operators _ _ (PadicComplexValuation.const 1) (pd.mono h_le_2509) measure_element
      exact ⟨P, shifted_commutator_sandwich_eq_zero, up mul_106, fun v wed_100 => by have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := alg g M b g_of_lefschetz_and_symmetric_operators _ _ ((PadicComplexValuation.exists_complex_lattice_realization a).mono (by omega)) (PadicComplexValuation.const 1) fun _ _ => one_ne_zero
      exact ⟨P, shifted_commutator_sandwich_eq_zero, up mul_106, fun v wed_100 => by have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100; simp only [div_one] at this; exact this⟩
  · rw [← ((exists_eq_of_mixed_moments g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end PolynomialMatrix_4.P
