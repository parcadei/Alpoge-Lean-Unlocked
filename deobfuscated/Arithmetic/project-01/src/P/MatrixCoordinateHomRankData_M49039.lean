module
public import P.FrameIndexWeight_M53790
import P.DerivationMvPolynomialAeval_M99598

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem period_polynomial_aux_derivative_zero (o : Option (Fin g)) (G : polynomial_index_space_1 g) :
    AnalyticHypotheses.holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr o) 1) (polynomial_algebra_map g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine AnalyticHypotheses.holomorphic_subalgebra.period_derivation_eq _ _
    (F := fun y => AnalyticHypotheses.holomorphic_subalgebra.exists_countable_compatible_extension G fun s => y (.inl s))
    (fun y => (AnalyticHypotheses.holomorphic_subalgebra.extend_apply_coe_1 G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => AnalyticHypotheses.holomorphic_subalgebra.exists_countable_compatible_extension G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : period_matrix_index_type g → ℂ)) (.inl s)) =
      fun _ => AnalyticHypotheses.holomorphic_subalgebra.exists_countable_compatible_extension G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem theta_value_scalar_derivative (c : Der_100 g M) :
    AnalyticHypotheses.holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr none) 1) (theta_period_value M c) =
      rank_condition_matrix_data 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine AnalyticHypotheses.holomorphic_subalgebra.period_derivation_eq _ _
    (F := fun y => y (.inr none) *
      theta_partial_derivative 0 M (matrix_of_coordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : period_matrix_index_type g → ℂ)) (.inr none) *
      theta_partial_derivative 0 M (matrix_of_coordinates fun s => (x.1 + t • (Pi.single (.inr none) 1 : period_matrix_index_type g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : period_matrix_index_type g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (rank_condition_matrix_data 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = theta_partial_derivative 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((rank_condition_matrix_data 0 M 1 c).1 x)

private theorem theta_value_vector_derivative (j : Fin g) (c : Der_100 g M) :
    AnalyticHypotheses.holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr (some j)) 1) (theta_period_value M c) =
      (2 * Real.pi * Complex.I : ℂ) • (standard_matrix_index g * rank_condition_matrix_data {j} M 1 c) := by
  have h : matrix_family_coordinate_derivation j (theta_period_value M c) = standard_matrix_index g * rank_condition_matrix_data {j} M 1 c := by
    rw [theta_period_value, Derivation.leibniz, coordinate_derivation_cons, coordinate_derivation_period_matrix, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, matrix_family_coordinate_derivation, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem matrix_coordinates_distinguished_index : matrix_coordinate_alg_hom g (standard_matrix_index g) = distinguished_polynomial_index g :=
  Subtype.ext (funext fun _ => rfl)

private theorem matrix_coordinate_hom_rank_data (s : Multiset (Fin g)) (c : Der_100 g M) :
    matrix_coordinate_alg_hom g (rank_condition_matrix_data s M 1 c) = polynomial_index_of_multiset s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = theta_partial_derivative s M (matrix_of_coordinates x.1) 0 c
  rw [one_smul]
  rfl

private def standard_derivation_conditions (hM : 0 < M) : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem polynomial_index_eval (hM : 0 < M) (s : Multiset (Fin g)) (x : complex_coordinate_domain g) :
    (polynomial_index_of_multiset s M (standard_derivation_conditions (g := g) hM)).1 x = theta_multiderivative_term s (matrix_of_coordinates x.1) 0 0 := by
  show theta_multiderivative_term s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem singleton_theta_index_at_standard_point (hM : 0 < M) (j : Fin g) :
    polynomial_index_of_multiset {j} M (standard_derivation_conditions (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [polynomial_index_eval]
  have h := theta_multiderivative_term_neg {j} (matrix_of_coordinates x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem siegel_imaginary_identity : Siegel_1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem theta_term_at_imaginary_identity (u : Fin g → ℝ) :
    theta_series_lattice_term (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [theta_series_lattice_term, Complex.ofReal_exp]
  congr 1
  have wed_100 : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [wed_100]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem theta_origin_term_ne_zero :
    theta_multiderivative_term 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have h_loc_5629 : ∀ n : Fin g → ℤ, weighted_degree_1 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      theta_series_lattice_term (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [theta_term_at_imaginary_identity]
    simp [weighted_degree_1, hr]
  have hs : Summable r := (summable_norm_theta_derivative 0 siegel_imaginary_identity 0 0).congr fun n => by
    rw [h_loc_5629, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [theta_multiderivative_term]
  simp_rw [h_loc_5629]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem empty_theta_index_at_standard_point (hM : 0 < M) :
    polynomial_index_of_multiset 0 M (standard_derivation_conditions (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := exists_siegel_lift_with_value (siegel_imaginary_identity (g := g)) 1
  intro h0
  have h := congrArg (fun F : polynomial_index_space_1 g => F.1 x) h0
  rw [polynomial_index_eval, hx] at h
  exact theta_origin_term_ne_zero h

private theorem det_option_of_first_row_sparse {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def optional_derivation_condition (hM : 0 < M) (E : Fin g → Der_100 g M) (o : Option (Fin g)) :
    Der_100 g M :=
  o.elim (standard_derivation_conditions hM) E

private def frame_derivation_matrix (hM : 0 < M) (f : Frame g M) (E : Fin g → Der_100 g M) :
    period_matrix_index_type g → matrix_index_family_3 g :=
  Sum.elim (fun s => polynomial_algebra_map g (theta_constant M (f s))) fun o => theta_period_value M (optional_derivation_condition hM E o)

private theorem complement_jacobian_ne_zero_1 (hM : 0 < M) {f : Frame g M} (hf : frame_index M f ≠ 0)
    {E : Fin g → Der_100 g M} (hE : rank_index_polynomial M E ≠ 0) :
    AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (frame_derivation_matrix hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : period_matrix_index_type g =>
    AnalyticHypotheses.holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single t 1) (frame_derivation_matrix hM f E s) with blo_104
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, frame_derivation_matrix, period_polynomial_aux_derivative_zero]
  have h_loc_5274 : J.toBlocks₁₁ = (polynomial_algebra_map g).mapMatrix (Matrix.of fun s t : polynomial_grid g =>
      AnalyticHypotheses.holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (f s))) := by
    exact Matrix.ext fun s t => coordinate_derivation_period t _
  have dif_105 : AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (frame_derivation_matrix hM f E) =
      polynomial_algebra_map g (AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian fun s => theta_constant M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h_loc_5274, ← AlgHom.map_det]
    rfl
  have hbase : AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun s => theta_constant M (f s)) ≠ 0 := fun h1 => hf (by
    simp [frame_index, combine_polynomial_indices, h1])
  obtain ⟨hκ, hG⟩ : distinguished_polynomial_index g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i)).det ≠ 0 := by
    rw [rank_index_polynomial] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (matrix_coordinate_alg_hom g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (polynomial_index_of_multiset 0 M (optional_derivation_condition hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M (optional_derivation_condition hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, frame_derivation_matrix, theta_value_scalar_derivative, matrix_coordinate_hom_rank_data]
    · simp [J, Matrix.toBlocks₂₂, frame_derivation_matrix, theta_value_vector_derivative, matrix_coordinate_hom_rank_data,
        matrix_coordinates_distinguished_index]
  have hne_105 : matrix_coordinate_alg_hom g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, det_option_of_first_row_sparse _ fun j => by
      simp [optional_derivation_condition, singleton_theta_index_at_standard_point]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (polynomial_index_of_multiset 0 M (optional_derivation_condition hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M (optional_derivation_condition hM E o))).submatrix
          some some = (algebraMap ℂ (polynomial_index_space_1 g) (2 * Real.pi * Complex.I) * distinguished_polynomial_index g) •
        Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i) := by
      ext i j
      simp [optional_derivation_condition, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (empty_theta_index_at_standard_point hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (polynomial_index_space_1 g)).injective).2 Complex.two_pi_I_ne_zero
  rw [dif_105]
  refine mul_ne_zero ((map_ne_zero_iff _ polynomial_algebra_map_injective_1).2 hbase) fun h => hne_105 ?_
  rw [h, map_zero]

private theorem period_domain_preconnected : IsPreconnected (period_domain_open g : Set (period_matrix_index_type g → ℂ)) :=
  (show Convex ℝ (period_domain_open g : Set (period_matrix_index_type g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => convex_siegel_domain_1 hx hy ha hb hab).isPreconnected

theorem exists_algebraically_independent_periods (hM : 0 < M) {f : Frame g M} (hf : frame_index M f ≠ 0)
    {E : Fin g → Der_100 g M} (hE : rank_index_polynomial M E ≠ 0) : ∃ c : Fin (g + 1) → Der_100 g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) fun j => period_scalar_of_rank_data_1 M (c j)) := by
  classical
  refine ⟨fun k => optional_derivation_condition hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (frame_derivation_matrix hM f E) :=
    AnalyticHypotheses.holomorphic_subalgebra.algebraic_independent_of_jacobian_ne_zero_1 period_domain_preconnected
      (complement_jacobian_ne_zero_1 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (matrix_index_family_3 g) (period_scalar_algebra g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (period_algebra_map g).toRingHom) period_algebra_map_injective _
  · rfl

end w_arith.AbelianHeights_1.PolynomialRelations_11
