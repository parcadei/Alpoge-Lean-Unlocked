import P.PadicComplexValuation_M63054
import P.NormKroneckerEqMul_M18682
import P.EvalWeightedHomogeneousScale_M06784
import P.CentralizerCommuteImage_M18030
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace differentiable_function_integral_estimate
open SiegelGeometry is_admissible_matrix NumberField
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E le_expansion)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 NormalizedWeightCoordinates definable_coordinate_bounds)
def symmetric_family_size_and_degree_bounds : Prop := ∀ g M c 𝒯, is_admissible_matrix.Num_100 g M c 𝒯 → ∀ (r : ℕ) (𝔲 : is_admissible_matrix.Sub r) R, ContainsSpecialLinear_1 R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → finite_index_span_condition 𝔲 R → ∃ D : dist_le_of_observable_family_close g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def algebraic_coordinate_data_card_bound : Prop := uniform_matrix_bound_1 6 fun g r M 𝔲 D R => ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, NormalizedWeightCoordinates M 𝔲 T ∧
  ∀ (k : Equ_100) [NumberField k], galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ (galois_equivariant_correspondence_growth.RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T))).ncard ≤ E 9 R
def lie_closed_subspace_expression_bound : Prop := ∀ (g r : ℕ) (𝔲 : is_admissible_matrix.Sub r) R, finite_index_span_condition 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, rational_block_condition A) → PolynomialExpressionBound 𝔩 N →
  PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) (N + R)
theorem rep_top_eq_smul.exi_138 {k g r M R : ℕ} (l : Ari_100 k g M) (h : rep_top_eq_smul g r M R) : ContainsSpecialLinear_1 R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.indexed_integral_expression.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (le_expansion 95 M).trans h.1⟩
end differentiable_function_integral_estimate

namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry
open PolynomialMatrix_4 (E ContainsSpecialLinear_1 Le)
variable {g r : ℕ}
theorem expression_bound_of_finite_index {𝔩 : Lie (g + r)} {N : ℕ} (h : finite_index_span_condition 𝔩.toSubmodule N) : PolynomialExpressionBound 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem finite_index_span_doubled (m1 : block_coordinate_linearity_and_recovery) {𝔲 : Sub r} {X : ℕ} (h : finite_index_span_condition 𝔲 X) : finite_index_span_condition (bounded_doubled_coordinates g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (bounded_doubled_coordinates g 𝔲).toSubmodule | rational_matrix_size_bound X A}) h
    (assemble_block_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, bounded_matrix_iff.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = bounded_aeval_of_common_denominator 0 0 0 (rational_box_approximation_of_definable_1 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (spe_100 g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]; done) | exact ⟨B x y, b x y, by simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]⟩
theorem bounded_integral_matrix_span {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : finite_index_span_condition U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, rational_box_approximation_of_definable_1 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * analytic_growth_bound_of_local_estimates (m × n) N) : ℕ)) → z ∈ H) (a) (ha : rational_box_approximation_of_definable_1 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * analytic_growth_bound_of_local_estimates (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := modular_transition h ((extend_matrix_subspace ℝ U).smul_mem 2⁻¹ (real_matrix_mem_base_change ha))
    generalize Fintype.card (m × n) * analytic_growth_bound_of_local_estimates (m × n) N = K at c determinant_product_equations_of_fintype
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (determinant_product_equations_of_fintype i j)
      rw [show ((2⁻¹ : ℝ) • exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [exists_positive_trace_ratio]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z map_zeta_ratio_inv_action fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((int_matrix_cast ℚ).map_sub a z) (U.sub_mem ha map_zeta_ratio_inv_action)) fun i j => (k i j).2)
def complex_linear_map_of_rational (o : analytic_index_space r) : IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ where
  toFun S := exi_110 o ⬝ᵥ S *ᵥ exi_110 o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem smooth_rational_linear_hypersurface (o : analytic_index_space r) : SmoothHypersurfaces_1 1 (complex_linear_map_of_rational o) := bounded_matrix_iff.2 fun i j => by
  have e : complex_linear_map_of_rational o (single i j 1) = exi_110 o i * exi_110 o j := by
    change exi_110 o ⬝ᵥ single i j 1 *ᵥ exi_110 o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, exi_110 o j = 0 ∨ exi_110 o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [exi_110, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem card_involution_representation_le (r : ℕ) : Fintype.card (galois_equivariant_correspondence_growth.InvolutionPreservingRepresentation r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem card_analytic_index_le (r : ℕ) : Fintype.card (analytic_index_space r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (card_involution_representation_le r) 1
theorem exists_least_commutator_stable_submodule {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinear_1 R) (hr : r ≤ R) (h : finite_index_span_condition 𝔲 R) : ∃ (K : ℕ) (t : Set (analytic_index_space r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.configuration_permutation_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (analytic_index_space r → ℚ) → Matrix Unit (analytic_index_space r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (analytic_index_space r) ℚ) := ⨅ v ∈ C.configuration_permutation_subgroup 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.configuration_permutation_subgroup 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : BlockNormalFormConditions U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.configuration_permutation_subgroup 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, wed_100, rfl⟩
      refine bounded_matrix_iff.2 fun i o => (wed_100.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, wed_100, rfl⟩
      exact (e v x).trans (hx v wed_100.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • complex_linear_map_of_rational o) S = ∑ o, x () o * C.cartier_operator_of_perfect_field S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • complex_linear_map_of_rational o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((smooth_rational_linear_hypersurface o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × analytic_index_space r) * analytic_growth_bound_of_local_estimates (Unit × analytic_index_space r) (analytic_growth_bound_of_local_estimates (Unit × analytic_index_space r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.configuration_permutation_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × analytic_index_space r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (card_analytic_index_le r).trans (PolynomialMatrix_4.valuation_comparison_of_relations hB (((Le.measure_singleton_eq_zero hr).mul (Le.measure_singleton_eq_zero hr)).add Le.exists_exponential_counting_parameters))
    have h2 := (convex_chart_of_exponential_bound hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact PolynomialMatrix_4.con_101 hB (Le.mono (Le.mul Le.exists_exponential_counting_parameters (Le.mul (Le.measure_singleton_eq_zero h1) (((finite_matrix_bound_of_card_le _ _ h1).mono (j := 10)).val
      ((finite_matrix_bound_of_card_le _ _ h1).val (((Le.measure_singleton_eq_zero h2).mul (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 1 R)))).add Le.exists_exponential_counting_parameters))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((int_matrix_cast ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (analytic_index_space r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => bounded_integral_matrix_span (finite_index_span_of_local_estimate q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => analytic_index_space r → ℤ) ())) (fun z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => hH (a := z ()) ⟨(hU _).1 map_zeta_ratio_inv_action, fun o => by
        have := determinant_product_equations_of_fintype () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem map_mod_principal_compatibility_1 {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinear_1 R) (hr : r ≤ R) (h : finite_index_span_condition 𝔲 R) {s : Finset (galois_equivariant_correspondence_growth.InvolutionPreservingRepresentation r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => galois_equivariant_correspondence_growth.map_mod_principal S.1 m.1) (e : 𝔲) (m : s) (h1 : galois_equivariant_correspondence_growth.map_mod_principal e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → galois_equivariant_correspondence_growth.map_mod_principal e.1 m'.1 = 0) (m' : galois_equivariant_correspondence_growth.InvolutionPreservingRepresentation r) : (galois_equivariant_correspondence_growth.map_mod_principal e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (complex_linear_map_of_rational (some a.1.1))
  have q : BlockNormalFormConditions W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => complex_linear_map_of_rational (some a.1.1), by rintro _ ⟨a, rfl⟩; exact smooth_rational_linear_hypersurface _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := finite_index_span_of_local_estimate ((block_normal_form_of_finite_span h).log_quadratic_bound q)
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ : ∃ x ∈ 𝔲 ⊓ W, rational_matrix_size_bound (analytic_growth_bound_of_local_estimates (Fin r × Fin r) (analytic_growth_bound_of_local_estimates (Fin r × Fin r) R + 1)) x ∧ complex_linear_map_of_rational (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (complex_linear_map_of_rational (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (smooth_rational_linear_hypersurface (some m.1)).val deformed_anticommutator
  obtain ⟨w, -, twm_100⟩ := (smooth_rational_linear_hypersurface (some m')).val deformed_anticommutator
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change complex_linear_map_of_rational (some a.1) x = complex_linear_map_of_rational (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← determinant_product_equations_of_fintype, show complex_linear_map_of_rational (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show complex_linear_map_of_rational (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← determinant_product_equations_of_fintype] at cubic_parameter_bound
  have e2 : galois_equivariant_correspondence_growth.map_mod_principal e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff cubic_parameter_bound, twm_100, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (convex_chart_of_exponential_bound hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at map_zeta_ratio_inv_action
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 cubic_parameter_bound)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 map_zeta_ratio_inv_action).trans (PolynomialMatrix_4.con_101 hB (Le.mono ((Le.measure_singleton_eq_zero h2).mul (Le.mul Le.exists_exponential_counting_parameters (((finite_matrix_bound_of_card_le _ _ h2).mono (j := 11)).val
      (((finite_matrix_bound_of_card_le _ _ h2).val (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 1 R))).add Le.exists_exponential_counting_parameters)))))))
theorem bounded_coefficients_det_transform (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {M R : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (hB : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hr : r ≤ R) :
    D.BoundedCoefficientFamily (theta_coordinate_value_pow_four_transform g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.exists_ideal_of_rational_blocks G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := exists_uniform_finite_index_bound l.scalar_field_condition _ (convex_chart_of_exponential_bound hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, expression_bound_of_finite_index (finite_index_span_condition_mono this (PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 hB (pf.val Le.exists_exponential_counting_parameters).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => mem_orbit_closure_of_mem _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact matrix_action_mem_of_maps_le G l (germ_computable_of_mem l h) h'
end is_admissible_matrix.period_coordinate_list

namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open PolynomialMatrix_4 (Le)
theorem integral_estimate_of_matrix_condition (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight) (cl : intermediate_field_matrix_condition_8) : differentiable_function_integral_estimate.symmetric_family_size_and_degree_bounds := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM auxiliary_polynomial_substitution_1 sp
  obtain ⟨K, t, hK', hK, hφ⟩ := period_coordinate_list.exists_least_commutator_stable_submodule hB hr sp
  classical
  have b := combine_algebra_blocks g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := exists_ideal_of_rational_blocks G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (is_admissible_complex_matrix g r M →₀ ℕ) := {β | ∀ v ∈ configuration_permutation_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (analytic_index_space r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [differential_height_of_entry_bound, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have is_compatible_lie_extension : 0 < Fintype.card (analytic_index_space r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have exists_symplectic_action_with_shift : Fintype.card (analytic_index_space r) * (K + 1) ≤ PolynomialMatrix_4.E 3 R := PolynomialMatrix_4.con_101 hB (Le.mul (Le.hei_100 (period_coordinate_list.card_analytic_index_le r)
    (((Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr)).mul (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr))).add Le.exists_exponential_counting_parameters)) ((Le.measure_singleton_eq_zero hK').add Le.exists_exponential_counting_parameters))
  generalize Fintype.card (analytic_index_space r) * (K + 1) = N at dA is_compatible_lie_extension exists_symplectic_action_with_shift
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ PolynomialMatrix_4.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : is_admissible_complex_matrix g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (PolynomialMatrix_4.con_101 hB (((Le.measure_singleton_eq_zero exists_symplectic_action_with_shift).add Le.exists_exponential_counting_parameters).pow (Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (differentiable_function_integral_estimate.R.card_admissible_matrices_le hB hg' hr hM)))))
  obtain ⟨α, hα, reindex_sigma_of_admissible⟩ : ∃ α : Fin n → is_admissible_complex_matrix g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', monomial_compatibility 𝔲 (α i) (α i') := fun i i' => exponent_relation_iff.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : analytic_index_space r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun _ => K + 1) fun v _ => by rw [weight_eq_sum_1, degree_update_eq]
  choose ι hι using fun c (k : is_admissible_complex_matrix g r M) => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [weight_eq_sum_1, map_add, degree_update_eq, normalized_inverse_data_single, up]
  choose matrix_family_bilinear_form hp using fun c i => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares (α i))) fun v h => by rw [← hα i v h, weight_eq_sum_1, degree_update_eq, weight_eq_sum_1]
  have matrix_lift_compatibility : ∀ c β, β + degree β • α (i₀ c) = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, normalized_inverse_data_single, rename_single_eq_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, rename_single_eq_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), ∃ (m : ℕ) (d : analytic_index_space r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : analytic_index_space r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun o => (K + 1 + a o).toNat) fun v wed_100 => by
        rw [weight_eq_sum_1, degree_update_eq, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v wed_100, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_loc_21736, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_loc_21736]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have mul_vec_antilinear_ne_zero : ∀ {x : is_admissible_complex_matrix g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, local_congruence_of_intertwining x (det_rename_update_eq_update_row c d) ≠ 0 := fun h d => by
    rw [monomial_eval_eq_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : Finset (is_admissible_complex_matrix g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, monomial_compatibility 𝔲 β β') →
      ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : analytic_index_space r → ℕ), ∀ o, norm_sq_mul_pow_le_sum_of_squares β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (norm_sq_mul_pow_le_sum_of_squares β₀), fun o => _ - norm_sq_mul_pow_le_sum_of_squares β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (det_rename_update_eq_update_row c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (norm_sq_mul_pow_le_sum_of_squares β o : ℤ) - norm_sq_mul_pow_le_sum_of_squares β₀ o) ((hφ _).2 fun v wed_100 => by
        have := exponent_relation_iff.1 (hs β hβ β₀ hβ₀) v wed_100
        rw [weight_eq_sum_1, weight_eq_sum_1, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) = det_rename_update_eq_update_row c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [matrix_lift_compatibility]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨det_rename_update_eq_update_row c d₀ + m • α (i₀ c), degree z₀, monomial_ne_zero_iff.1 (by
      rw [monomial_eval_add, local_congruence_smul, h₀]; exact mul_ne_zero (mul_vec_antilinear_ne_zero hc _) (pow_ne_zero _ (mul_vec_antilinear_ne_zero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension ?_)
    rw [← degree_linear_combination dg, ← degree_linear_combination dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : analytic_index_space r → FiniteRelationWitnesses g M, ∀ i, (∀ x : is_admissible_complex_matrix g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → local_congruence_of_intertwining x (α i) ≠ 0) → i ∈ V, auxiliary_polynomial_substitution_1,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, relation_term_self_adjoint_projection⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, family_projection_1, hρ⟩ => ?_, ?_⟩,
    fun π i => reindex_sigma_of_admissible _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (PolynomialMatrix_4.up exists_symplectic_action_with_shift)⟩
  · choose c hc using (b.off T hT).2
    exact mul_vec_antilinear_ne_zero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => local_congruence_of_intertwining (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 relation_term_self_adjoint_projection i (hc i h)
    have log_deriv_sum_eq_zero_of_prod_eq_one : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → local_congruence_of_intertwining y z = local_congruence_of_intertwining y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension (by rw [← degree_linear_combination dg, ← degree_linear_combination dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, linear_combination_congruence, linear_combination_congruence, e, sub_self]
      rwa [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (Set.range fun o i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) (fun i => y (matrix_family_bilinear_form c i))
      (fun i => hc _ fun x _ h => hp c i ▸ mul_vec_antilinear_ne_zero h _) fun p q h => by
        have := log_deriv_sum_eq_zero_of_prod_eq_one (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (p i)) (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (det_rename_update_eq_update_row c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [local_character_sum, monomial_single_eq_pow] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have frame_residual : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ mul_vec_antilinear_ne_zero h _
    have mixed_anticommutator_eq_scaled_delta : ∀ k, (∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (ex_pow_succ_ne_zero _) (hc _ fun x a a' => by
      rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one]; exact mul_ne_zero (mul_vec_antilinear_ne_zero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      mixed_anticommutator_eq_scaled_delta _ fun x a _ => a u h⟩, fun o => ⟨c o, mixed_anticommutator_eq_scaled_delta _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_2]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change local_congruence_of_intertwining _ _ = 0
              rw [h₀, monomial_eval_eq_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := eval_weighted_homogeneous_scale (M := M) l evr_100 hT fun o => mul_ne_zero (ex_pow_succ_ne_zero (τ o))
              (mul_vec_antilinear_ne_zero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← homogeneous_ideal_vanishes_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change local_congruence_of_intertwining _ _ = _; rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one])
        rw [map_mul, eval_X, eval_bind_2] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left frame_residual
    refine ⟨T, hT, div_eq_of_homogeneous_elimination_1 (compatible_images_preserve_relation dg par) (polarization_symm ⟨y (i₀ c) ^ N, pow_ne_zero _ frame_residual, funext fun i => ?_⟩)⟩
    have := log_deriv_sum_eq_zero_of_prod_eq_one (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (matrix_family_bilinear_form c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← matrix_lift_compatibility, dg])
    simp only [monomial_eval_add, monomial_single_eq_pow, pow_one, monomial_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, weighted_idempotent_presentation]
    refine (monomial_mul_1 _ _ _).trans ?_
    rw [monomial_exp_eq_exp_weight, weight_eq_sum_1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', monomial_compatibility 𝔲 β β' → local_congruence_of_intertwining (co M T') β * local_congruence_of_intertwining (co M T) β' = local_congruence_of_intertwining (co M T') β' * local_congruence_of_intertwining (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := exists_field_endomorphism_of_stable_prime (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, compare_compatible_matrix_images α (co M T') (j i) = ρ ^ e * ∏ i, compare_compatible_matrix_images α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (local_congruence_of_intertwining (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (monomial_compatible_of_eq (by simp))
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (configuration_permutation_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← monomial_eval_eq_prod]
        rw [div_eq_div_iff (mul_vec_antilinear_ne_zero hc _) (mul_vec_antilinear_ne_zero hc _)]
        exact cr _ _ (exponent_relation_iff.2 fun v wed_100 => by rw [weight_eq_sum_1, weight_eq_sum_1, degree_update_eq, degree_update_eq, h v wed_100])
    obtain ⟨a, S, m, e2⟩ := exists_affine_subspace_representation hw
    obtain ⟨m', spe_100⟩ := idempotent_glue_coefficient l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, ex_pow_succ_ne_zero a, funext fun k => by
      rw [e1, Pi.smul_apply, spe_100, weighted_idempotent_presentation, e2, determinant_product_equations_add, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine div_eq_of_homogeneous_elimination_1 ?_ (compatible_images_preserve_relation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, ex_pow_succ_ne_zero (sq_box_card_le_pow (α (i₀ c)) S), funext fun i =>
      (local_congruence_twist_eq_phase_mul l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m) (α i)).trans (by rw [box_card_independent_of_basis (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end is_admissible_matrix.C

namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField
open PolynomialMatrix_4 (Le)
variable {g r : ℕ}
theorem submodule_condition_of_graded_generators (l : ComplexMatrixIdentities) : differentiable_function_integral_estimate.lie_closed_subspace_expression_bound := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ A ∈ bounded_doubled_coordinates g 𝔲, exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.group_field_condition g r).1 ℚ).1 _).1 ((l.group_field_condition g r).2.2.1 γ hγ).1
    have := (((l.group_field_condition g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PlaceSpecialization])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← germ_value_mul, mul_inv_cancel, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bilinear_operation_bound]
  obtain ⟨γ₀, h0, hc⟩ := period_coordinate_list.expression_bound_of_finite_index (period_coordinate_list.finite_index_span_doubled (g := g) l.scalar_field_condition sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have galois_valuation_estimate := lie_le_block_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (bounded_doubled_coordinates g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((bounded_doubled_coordinates g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (galois_valuation_estimate hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (galois_valuation_estimate hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : bounded_doubled_coordinates g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := bounded_doubled_coordinates g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem exists_bounded_lie_span_data (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯)
    {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {R : ℕ} (hB : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hr : r ≤ R) (sp : finite_index_span_condition 𝔲 R) :
    ∃ n : ℕ, n ≤ PolynomialMatrix_4.E 3 R ∧ ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, NormalizedWeightCoordinates M 𝔲 T ∧
      ∀ (k : Equ_100) [NumberField k], galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ (RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T))).ncard ≤ n := by
  classical
  have hu : OrthogonalMatrixSplitting 𝔲 := D.symm
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := exists_bijective_reduction hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ extend_matrix_subspace ℂ 𝔲, ∀ m', centralizer_commute_image S (some m') = ∑ m : s, centralizer_commute_image S (some m.1) * map_mod_principal (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', map_mod_principal (∑ m : s, map_mod_principal A m.1 • e m).1 m' = ∑ m : s, map_mod_principal A m.1 * map_mod_principal (e m).1 m' := fun m' => by
        simp [map_mod_principal, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, map_mod_principal A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, map_mod_principal (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [rational_image_eq_mod_principal]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [centralizer_commute_image]
    | add x y _ _ a b => simp only [centralizer_image_add, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [centralizer_coordinate_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × InvolutionPreservingRepresentation r, (map_mod_principal (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : analytic_index_space r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (PolynomialMatrix_4.E 2 R) (r * r) := (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr)).mul (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr))
  have bracket_quadratic_form_le : Le 4 (PolynomialMatrix_4.E 2 R) q := Le.hei_100 (Finset.prod_le_pow_card _ _ (PolynomialMatrix_4.E 2 R) fun x _ =>
    period_coordinate_list.map_mod_principal_compatibility_1 hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.measure_singleton_eq_zero le_rfl).pow (Le.hei_100 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (period_coordinate_list.card_involution_representation_le r)) (period_coordinate_list.card_involution_representation_le r)) (r2.mul r2)))
  refine ⟨Ω.card, PolynomialMatrix_4.con_101 hB (Le.hei_100 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (bracket_quadratic_form_le.pow (Le.hei_100 (period_coordinate_list.card_analytic_index_le r) (r2.add Le.exists_exponential_counting_parameters)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (combine_algebra_blocks.off p hp).2
  let t : s → ℂ := fun m => Complex.log (is_admissible_matrix.co M p (none, cc none) / is_admissible_matrix.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : WittCoordinateLift r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ extend_matrix_subspace ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T = _ := fun T h => (((l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have affine_combination_mem_target : p + idempotent_glue_mul g S ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have orthogonal_projection_compatibility : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : is_admissible_matrix.co M (p + idempotent_glue_mul g S) (none, cc none) ≠ 0 := by
    rw [co_add_idempotent_glue l b.hB1 M hu hp hS, centralizer_image_none, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, is_admissible_matrix.co M (p + idempotent_glue_mul g S) (some m, cc (some m)) = is_admissible_matrix.co M (p + idempotent_glue_mul g S) (none, cc none) := fun m hm => by
    have : centralizer_commute_image S (some m) = t ⟨m, hm⟩ := by
      have : centralizer_commute_image S (some m) = ∑ a : s, t a * centralizer_commute_image ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, centralizer_commute_image, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, rational_image_eq_mod_principal, show ∀ a : s, map_mod_principal (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_idempotent_glue l b.hB1 M hu hp hS, co_add_idempotent_glue l b.hB1 M hu hp hS, centralizer_image_none, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ orthogonal_projection_compatibility,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, affine_combination_mem_target, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := affine_combination_mem_target.1
  generalize p + idempotent_glue_mul g S = T at n0 n1 hk hT ⊢
  have sub : RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T)) ⊆ (fun ω : analytic_index_space r → ℂ => definable_coordinate_bounds fun i : is_admissible_complex_matrix g r M => is_admissible_matrix.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, exists_alg_equiv_of_fixed_values⟩ := b.analytic_polynomial_condition_13 g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (hσ _ (by rw [SiegelGeometry.dou_100, double_pair_locus_pow_four hg.field_tower_polynomial_criterion.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' exists_alg_equiv_of_fixed_values.2.1).1 (homogeneous_of_coordinate_eq (D.eval_ne_zero_iff_eventually hT)
      ((coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values)).trans (funext fun i => hσ _ (hk i))))
    have e2 := coordinate_estimates_map exists_alg_equiv_of_fixed_values
    rw [e1, coordinate_estimate_eq (((combine_algebra_blocks.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_idempotent_glue l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (centralizer_commute_image S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [centralizer_image_none, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (centralizer_commute_image S' (some m.1) * map_mod_principal (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [definable_coordinate_bounds, n1 _ m.2, centralizer_image_none, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (map_mod_principal (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × InvolutionPreservingRepresentation r => (map_mod_principal (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : centralizer_commute_image S' (some m.1) = 2 * n := mul_left_cancel₀ orthogonal_projection_compatibility (by linear_combination hn)
      have d : ((map_mod_principal (e m).1 m' : ℚ) : ℂ) * (map_mod_principal (e m).1 m').den = (map_mod_principal (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (map_mod_principal (e m).1 m')
      exact ⟨n * w * (map_mod_principal (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * centralizer_commute_image S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (definable_coordinate_bounds (is_admissible_matrix.co M T) i) := (G.f.siegel_algebra_condition_1 k.toSubfield (SiegelGeometry.ArithmeticMatrixTheory.countable_algebraic_subfield _ fun a h => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem exists_valuation_preserving_extension_1 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) : differentiable_function_integral_estimate.algebraic_coordinate_data_card_bound := fun g M lv r 𝔲 D R exists_common_period_mod_ideal p hp => by
  obtain ⟨hB, -, hr, -⟩ := exists_common_period_mod_ideal.1.exi_138 lv
  obtain ⟨n, n1, h⟩ := exists_bounded_lie_span_data G l b (exists_congruent_lift_of_small_coordinates g M lv).good D hB hr exists_common_period_mod_ideal.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (PolynomialMatrix_4.up n1)⟩⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth
