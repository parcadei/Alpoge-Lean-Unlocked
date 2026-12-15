import P.PolynomialExpressionBoundMapOfMonomial_M23094
import P.ExistsRingMapsWithNilpotentImages_M08509
import P.ScaledFromColsWeightLe_M34315
import P.IsDependentOverSetMono_M79974
import P.ArithmeticValuationConditionHolds_M06449

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.W.elliptic_derivative_bound
open Matrix Finset finite_scale_index finite_scale_index.L AckermannBounds_1 finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra finite_scale_index.is_adjoint_weight_basis.int_102 Filter
open PolynomialMethods.FiniteVariableFamily (Sc IntegralMatrixRealization exists_bounded_annihilator_rat graded_fraction_filtration_bound height_growth_bounds_iff)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over Pair)
open finite_scale_index.polynomial_differentiation_condition_1 (ModularDivisibilityData)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4 * k] R) x
def matrix_degree_condition_1 (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem optional_place_transition (h : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] (exists_uniform_valuation_bound_of_is_algebraic^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := is_dependent_over_set_mono_1 h (iterate_le_iterate_of_le (by omega) R)
theorem matrix_degree_condition_1.up (h : matrix_degree_condition_1 R i M) (e : i ≤ k := by omega) : matrix_degree_condition_1 R k M := fun u v => (h u v).up e
theorem Z.pol_100 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  optional_place_transition (dependent_sum_of_card_le_1 (n.trans (le_iterate_bounded_step _ R)) fun j _ => h j)
theorem matrix_degree_condition_1.pol_100 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, matrix_degree_condition_1 R k (f j)) : matrix_degree_condition_1 R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.pol_100 n fun j => h j u v
theorem matrix_degree_of_weighted_bounds {m : ℕ} {M : transform_compatible m ℚ} (h : (FiniteVariableFamily.WeightedIrreducibilityBounds M).p R) : matrix_degree_condition_1 R k (bifiltration_and_deriv_compatibility_of_over M) := fun u v => Z.up (i := 0) (_root_.PolynomialMethods.K.ValuedSubfields_1.dependent_map (Rat.castHom ℝ) (exists_bounded_annihilator_rat (h u v)))
variable (g : ContainsSpecialLinear_1 R)
include g
theorem exists_rescaled_parameter_bounds (k : ℕ) : 2 ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R := le_trans (le_trans (by norm_num) g) (le_iterate_bounded_step k R)
theorem exists_combined_theta_data {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := exists_rescaled_parameter_bounds g (4 * k); exists_int_eq_coordinate (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := optional_place_transition (dependent_add_1 h h' (exists_rescaled_parameter_bounds g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := optional_place_transition (dependent_mul h h' (exists_rescaled_parameter_bounds g _))
theorem matrix_degree_condition_1.add (h : matrix_degree_condition_1 R k M) (h' : matrix_degree_condition_1 R k M') : matrix_degree_condition_1 R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem matrix_degree_condition_1.smul (h : Z R k x) (h' : matrix_degree_condition_1 R k M) : matrix_degree_condition_1 R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem matrix_degree_condition_1.tendsto_of_flat_valuation_transfer [DecidableEq a] : matrix_degree_condition_1 R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using exists_combined_theta_data (K := K) g (z := 1) (by simp), by simpa using exists_combined_theta_data (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem dot_singleton_coordinate {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.pol_100 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem matrix_degree_condition_1.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : matrix_degree_condition_1 R k A) (h' : matrix_degree_condition_1 R k C) : matrix_degree_condition_1 R (k + 2) (A * C) :=
  fun u v => dot_singleton_coordinate g l (h u) (h' · v)
theorem matrix_degree_condition_1.det {A : transform_compatible n K} (h : matrix_degree_condition_1 R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine optional_place_transition (dependent_sum_of_card_le_1 ?_ fun σ _ => Z.mul g (exists_combined_theta_data g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (optional_place_transition (dependent_finset_prod_1 (((card_fin n).trans_le l).trans (le_iterate_bounded_step _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (is_unit_factorial_of_le_1 R)).trans (iterate_le_iterate_of_le (k := 1) (by omega) R)
theorem matrix_degree_condition_1.exi_104 {A : transform_compatible n K} (h : matrix_degree_condition_1 R k A) : matrix_degree_condition_1 R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine matrix_degree_condition_1.smul g (dependent_inv (h.det g l)) fun x y => adjugate_apply A x y ▸ matrix_degree_condition_1.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using exists_combined_theta_data (K := K) g (z := 1) (by simp), by simpa using exists_combined_theta_data (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : IntegralLieBracket n} (s : projective_point_field_condition L R)
include s
theorem structure_constant_mem (u v w) : Z R k (L.c u v w : K) := exists_int_eq_coordinate ((s.2 u v w).trans (Nat.cast_le.2 (le_iterate_bounded_step _ R))) (one_le_two.trans (exists_rescaled_parameter_bounds g _))
theorem degree_ad_le {v : complex_coordinate_condition n K} (h : ∀ j, Z R k (v j)) : matrix_degree_condition_1 R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using dot_singleton_coordinate g s.1 h fun j => structure_constant_mem g s j x y
theorem scaled_matrix_degree_bound : matrix_degree_condition_1 R 3 (scaled_mul_mem_filtration L K) := fun u v => by
  simpa [scaled_mul_mem_filtration, trace, mul_apply] using Z.pol_100 (s := univ) ((card_fin n).trans_le s.1) fun x => dot_singleton_coordinate (K := K) (k := 0) g s.1 (structure_constant_mem g s u x) (structure_constant_mem g s v · x)
end

theorem coordinate_sq_le_inv_diag {n : ℕ} {M : transform_compatible n ℝ} (h : M.PosDef) (x : complex_coordinate_condition n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem exists_quadratic_form_comparison {m R : ℕ} (g : ContainsSpecialLinear_1 R) (l : m ≤ R) {Q b : transform_compatible m ℝ} (h : Q.PosDef) (p : matrix_degree_condition_1 R 20 Q) (r : matrix_degree_condition_1 R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have norm_bound_operator_action : ∀ x : ℝ, Z R 24 x → |x| ≤ (exists_uniform_valuation_bound_of_is_algebraic^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.PolynomialMethods.K.ValuedSubfields_1.arithmetic_valuation_condition_holds _ _ (_root_.PolynomialMethods.K.ValuedSubfields_1.dependent_map Complex.ofRealHom e)).1
  have t := exists_rescaled_parameter_bounds g 96
  have l' := l.trans (le_iterate_bounded_step 96 R)
  refine ⟨(exists_uniform_valuation_bound_of_is_algebraic^[96] R + 1) ^ 4, (pow_le_span_bounded_monomials (x := exists_uniform_valuation_bound_of_is_algebraic^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (special_linear_small_rank g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (coordinate_sq_le_inv_diag h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_bound_operator_action _ (p.exi_104 g l i i))) q0)
  replace r := fun i j => norm_bound_operator_action _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (exists_uniform_valuation_bound_of_is_algebraic^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have adjoint_relation_of_local_coordinates : (0 : ℝ) ≤ (exists_uniform_valuation_bound_of_is_algebraic^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear norm_bound_operator_action t p
  generalize ((exists_uniform_valuation_bound_of_is_algebraic^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) adjoint_relation_of_local_coordinates
theorem evaluation_via_divx {b : ℕ} (A : transform_compatible b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem sum_100 {n m : ℕ} {ρ B : Fin n → transform_compatible m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} {y : complex_coordinate_condition D.n ℝ}
theorem exists_exponential_counting_parameters (M : ℕ) : FiniteVariableFamily.EtaleSolution (FiniteVariableFamily.WeightedIrreducibilityBounds M) (FiniteVariableFamily.WeightedIrreducibilityBounds ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → transform_compatible m ℚ} (h : ∑ k, ρ k * B k = 1) : FiniteVariableFamily.determinant_product_equations (IntegralMatrixRealization ρ ψ a y z t e) 3 FiniteVariableFamily.WeightedIrreducibilityBounds fun N : ℕ => ∃ B : Fin D.n → transform_compatible m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((scaled_mul_mem_filtration D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .to_lang_silverman_variety (j := 1) (((((eventually_all.2 fun k => evaluation_via_divx (ρ k)).and (eventually_all.2 fun k => evaluation_via_divx (B k))).and
    ((eventually_all.2 fun k => evaluation_via_divx (e k)).and (evaluation_via_divx ψ))).and ((evaluation_via_divx ψ⁻¹).and ((evaluation_via_divx a).and (evaluation_via_divx (scaled_mul_mem_filtration D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (height_growth_bounds_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : transform_compatible n ℚ}, matrix_degree_condition_1 R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (graded_fraction_filtration_bound (is_dependent_over_set_mono_1 (h u v) (special_linear_small_rank g))).2
    have q : ∀ {M : transform_compatible m ℚ}, (FiniteVariableFamily.WeightedIrreducibilityBounds M).p R → matrix_degree_condition_1 R 0 M := fun h u v => exists_bounded_annihilator_rat (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, matrix_degree_condition_1 R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, sum_100 h, ⟨⟨fun k => o (r k).up, fun k => o (matrix_degree_condition_1.mul g l (r' k).up ((matrix_degree_condition_1.pol_100 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).exi_104 g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).exi_104 g l).up,
      o (q s.2.2.2.2.1).up, o ((scaled_matrix_degree_bound g d).exi_104 g d.1).up⟩
theorem trace_form_le (ρ : Fin D.n → transform_compatible m ℚ) (ψ a z t e) (h : y ∈ D.X) : FiniteVariableFamily.determinant_product_equations (IntegralMatrixRealization ρ ψ a y z t e) 3 FiniteVariableFamily.WeightedIrreducibilityBounds fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (bifiltration_and_deriv_compatibility_of_over (ρ k) * bifiltration_and_deriv_compatibility_of_over (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.exists_exponential_summability y *ᵥ u) :=
  .to_lang_silverman_variety (j := 1) (smooth_bilinear_compact_bound (SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 (local_approximation_bound.matrix_pos_def_of_mem h)) _) fun R g s => by
    have d := (height_growth_bounds_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := degree_ad_le (k := 0) g d s.1.2.1
    refine exists_quadratic_form_comparison g d.1 (local_approximation_bound.matrix_pos_def_of_mem h) ?_ fun k j => Z.up (Z.pol_100 ((card_fin _).trans_le l) fun i =>
      matrix_degree_condition_1.mul (k := 0) g l (matrix_degree_of_weighted_bounds (s.2.2.1 k)) (matrix_degree_of_weighted_bounds (s.2.2.1 j)) i i)
    have := matrix_degree_condition_1.smul g (exists_combined_theta_data g (z := -1) (by simp)) (matrix_degree_condition_1.mul g d.1 ((scaled_matrix_degree_bound g d).up (k := 6)) ((matrix_degree_condition_1.tendsto_of_flat_valuation_transfer g).add g
      (matrix_degree_condition_1.smul g (exists_combined_theta_data g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem matrix_square_form_le (ρ : Fin D.n → transform_compatible m ℚ) (ψ a y z t e) : FiniteVariableFamily.determinant_product_equations (IntegralMatrixRealization ρ ψ a y z t e) 3 FiniteVariableFamily.WeightedIrreducibilityBounds fun C : ℕ => ∀ u,
    |u ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over a * bifiltration_and_deriv_compatibility_of_over a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : transform_compatible m ℝ) *ᵥ u) :=
  .to_lang_silverman_variety (j := 1) (smooth_bilinear_compact_bound (SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 .one) _) fun _ g s =>
    exists_quadratic_form_comparison g s.2.1 .one (matrix_degree_condition_1.tendsto_of_flat_valuation_transfer g) (matrix_degree_condition_1.mul (k := 18) g s.2.1 (matrix_degree_of_weighted_bounds s.2.2.2.2.1) (matrix_degree_of_weighted_bounds s.2.2.2.2.1))
theorem exists_positive_trace_ratio (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, aeval_eq_zero_iff_of_prime_relation (t i) y = y) : FiniteVariableFamily.determinant_product_equations (IntegralMatrixRealization ρ ψ a y z t e) 3 FiniteVariableFamily.WeightedIrreducibilityBounds fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) :=
  .to_lang_silverman_variety (j := 1) (trace_eq_scaled_quadratic_form p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → v = 0
    · have := one_le_two.trans ((exists_rescaled_parameter_bounds g 0).trans (special_linear_small_rank g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, optional_sum_weight]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, exi_122, c0⟩ := o
    refine (trace_eq_scaled_quadratic_form p hy f).imp fun q h => ⟨graded_fraction_filtration_bound ?_, h⟩
    have d := (height_growth_bounds_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : bifiltration_and_deriv_compatibility_of_over (t i) * ad D.L ℝ y = ad D.L ℝ y * bifiltration_and_deriv_compatibility_of_over (t i) :=
      (hom_intertwines_ad (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : bifiltration_and_deriv_compatibility_of_over (t i) * bifiltration_and_deriv_compatibility_of_over (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have blo_106 := matrix_degree_condition_1.mul g d.1 (degree_ad_le (k := 0) g d s.1.2.1) ((matrix_degree_condition_1.tendsto_of_flat_valuation_transfer g).add g (matrix_degree_of_weighted_bounds (s.1.2.2 i)))
    have fx : bifiltration_and_deriv_compatibility_of_over (t i) * (ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i))) = ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) exi_122.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have mixed_monomial_coordinate : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact blo_106 j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + bifiltration_and_deriv_compatibility_of_over (t i))) *ᵥ Pi.single k 1 = v at n mv mixed_monomial_coordinate e1
    have com_109 : v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v ≠ 0 := (pairing_eq_of_polynomial_constraint ((mem_positive_part_iff_1 hy).1 mv) v).symm.trans_ne ((local_approximation_bound.matrix_pos_def_of_mem hy).dotProduct_mulVec_pos n).ne'
    have projective_line_zero_count : matrix_degree_condition_1 R 6 (optional_sum_weight ρ v) := matrix_degree_condition_1.pol_100 ((card_fin _).trans_le d.1) fun j => matrix_degree_condition_1.smul g (mixed_monomial_coordinate j) (matrix_degree_of_weighted_bounds (s.2.2.1 j))
    have map_zeta_ratio_inv_action : Z R 11 (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace := sq (optional_sum_weight ρ v) ▸ Z.pol_100 ((card_fin _).trans_le l) fun j =>
      matrix_degree_condition_1.mul g l (projective_line_zero_count.mul g l projective_line_zero_count) (matrix_degree_of_weighted_bounds (s.2.2.2.2.2.2 i)) j j
    have determinant_product_equations_of_fintype : Z R 11 (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := Z.up (dot_singleton_coordinate (k := 6) g d.1 (fun j => (mixed_monomial_coordinate j).up) fun j =>
      dot_singleton_coordinate g d.1 (fun u => (scaled_matrix_degree_bound g d j u).up) mixed_monomial_coordinate)
    obtain ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := is_dependent_over_set_mono_1 (map_zeta_ratio_inv_action.mul g (dependent_inv determinant_product_equations_of_fintype)) (special_linear_small_rank g)
    rw [e1, mul_inv_cancel_right₀ com_109] at projection_eq_of_bracket_eq_zero
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans projection_eq_of_bracket_eq_zero).trans
      (map_zero _).symm)⟩
open FiniteVariableFamily (EtaleSolution complex_scalar_tuple_condition) in
theorem fin {n N prime_dvd_of_deriv_eq_zero_of_residue_eq_zero coeff_add_2 C₁ C₂ i j j' k : ℕ} {matrix_reduction_of_auxiliary_bounds : Fin 2 → ℕ} (bN : EtaleSolution (IntegralMatrixRealization ρ ψ a y z t e) (FiniteVariableFamily.WeightedIrreducibilityBounds N) 3) (evr_100 : EtaleSolution (IntegralMatrixRealization ρ ψ a y z t e) (FiniteVariableFamily.WeightedIrreducibilityBounds C₁) 3)
    (blm_100 : EtaleSolution (IntegralMatrixRealization ρ ψ a y z t e) (FiniteVariableFamily.WeightedIrreducibilityBounds C₂) 3) (exists_common_pullback_ring : EtaleSolution ((FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 .top) (FiniteVariableFamily.WeightedIrreducibilityBounds prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) i) (bounded_aeval_int : EtaleSolution (FiniteVariableFamily.WeightedIrreducibilityBounds (n * n)) (FiniteVariableFamily.WeightedIrreducibilityBounds coeff_add_2) j)
    (evaluate_at : ∀ u, EtaleSolution ((FiniteVariableFamily.WeightedIrreducibilityBounds D).eve_100 (FiniteVariableFamily.WeightedIrreducibilityBounds (t u))) (FiniteVariableFamily.WeightedIrreducibilityBounds (matrix_reduction_of_auxiliary_bounds u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    EtaleSolution ((IntegralMatrixRealization ρ ψ a y z t e).eve_100 (FiniteVariableFamily.WeightedIrreducibilityBounds n))
      (FiniteVariableFamily.WeightedIrreducibilityBounds ((N.factorial + 1 + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero + 1) * coeff_add_2) * 20 + (matrix_reduction_of_auxiliary_bounds 0 + matrix_reduction_of_auxiliary_bounds 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ complex_scalar_tuple_condition h R → h ≤ i + j + j' + 3 → x ≤ complex_scalar_tuple_condition (i + j + j' + 3) R := fun p q => p.trans (FiniteVariableFamily.valuation_bound_mono_3 q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (evr_100.le R s.1) (by omega)
  have h3 := u (blm_100.le R s.1) (by omega)
  have h4 := u (exists_common_pullback_ring.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (bounded_aeval_int.le _ (((Nat.mul_le_mul s.2 s.2).trans (FiniteVariableFamily.exists_uniform_valuation_bound_of_is_algebraic R).2.1).trans (FiniteVariableFamily.exi_138 R).1)) (FiniteVariableFamily.iterate_add_2 j 1 R).ge) (by omega)
  have abv_100 := fun v => u ((evaluate_at v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have h_loc_9582 := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((FiniteVariableFamily.iterate_add_2 _ _ R).ge.trans (FiniteVariableFamily.valuation_bound_mono_3 l le_rfl))
  generalize complex_scalar_tuple_condition (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582
  refine le_trans ?_ ((exists_exponential_counting_parameters M).le M le_rfl)
  have := Nat.factorial_le h1
  have := abv_100 0
  have := abv_100 1
  show _ ≤ _
  gcongr⟩

end PolynomialMethods.W.elliptic_derivative_bound
