import P.ExistsIntermediateFieldWithIndepGenera_M74888
import P.WeightedPullbackData_M90512

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open ArithmeticCoordinates_1 (hom)
variable {D : IsHypersurfacePresentation} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y₀ : complex_coordinate_condition D.n ℝ}
  {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒞 : complex_coordinate_condition D.n ℝ → Prop}
theorem exists_quartic_duplication_matrix (c : ConvexCoordinateChart D β cd) (it : analytic_matrix_data.analytic_differentiability_condition_5) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (z : ContainsSpecialLinear_1 Z) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (DifferentialHeightData : RationalBoxApproximation.DifferentialHeightData D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : WeightedPullbackData β α q δ) (q0 : 0 < q) (com_109 : k ≠ 0) (c₀ : 𝒞 y₀) (fx : aeval_eq_zero_iff_of_prime_relation α y₀ = y₀) (li : ∀ u a, analytic_matrix_data.analytic_at_point D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (aeval_eq_zero_iff_of_prime_relation α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (differential_anticommutes_with_action D + 1) → Fin r)
    (n₀ : W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (differential_anticommutes_with_action D + 1) * (Δ * (w * (differential_anticommutes_with_action D + 1) + 1) ^ differential_anticommutes_with_action D + 1)) (hj : j = w * (differential_anticommutes_with_action D + 1) + 1)
    (l : differential_anticommutes_with_action D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (differential_anticommutes_with_action D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.OrthogonalTripotentDecomposition (M * q) k (f · i)) → LieStructureConstants D f → n ≤ Δ * (k + 1) ^ differential_anticommutes_with_action D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.OrthogonalTripotentDecomposition (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, is_dependent_over_set Z (t * η y i)) ∧ ∀ i, is_dependent_over_set Z (t * (k * (δ y ^ w * η (aeval_eq_zero_iff_of_prime_relation α y) i)))) :
    complex_coordinate_families_condition D (is_dependent_over_set (A 11 Z)) j η fun y I => W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : complex_coordinate_condition D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (aeval_eq_zero_iff_of_prime_relation α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (differential_anticommutes_with_action D + 1) → Fin r) → complex_coordinate_condition D.n ℝ → ℂ, ∀ I y, N I y = W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : complex_coordinate_condition D.n ℝ → ℂ, ∀ y, N' y = W.exists_auxiliary_polynomial_degree_bound D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have pair_eq_code_of_equality := differential_height_coordinate DifferentialHeightData
  have f1 : ∀ i, D.OrthogonalTripotentDecomposition (M * q) w (η · i) := fun i => orthogonal_decomposition_of_dvd (pair_eq_code_of_equality i) (dvd_mul_right M q)
  have f2 : ∀ i, D.OrthogonalTripotentDecomposition (M * q) w (η' · i) := fun i => tripotent_decomposition_congr (tripotent_decomposition_const_mul_1 k (h.exists_valuation_comparison_family M w _ (pair_eq_code_of_equality i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have map_ring_bifiltration_exp_mul_exp : ∀ I, D.OrthogonalTripotentDecomposition M (w * j) (N I) := fun I => tripotent_decomposition_congr (hj ▸ orthogonal_decomposition_pow (pr D M w r η β I M0 lie_word_functional_list pair_eq_code_of_equality c.bs).1 w) fun y _ => hN I y
  have lie_bracket_matrix_intertwine : D.OrthogonalTripotentDecomposition (M * q) (w * j) N' :=
    tripotent_decomposition_congr (hj ▸ orthogonal_decomposition_pow (pr D _ w r η' β I₀ (mul_pos M0 q0) (lie_word_functional_list.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have bracket_eq_zero_of_fixed := fun I => orthogonal_decomposition_of_dvd (map_ring_bifiltration_exp_mul_exp I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (aeval_eq_zero_iff_of_prime_relation α y) := fun y m => by
    have := c.det_scaled_derivations (g := fun x => k * δ x ^ w) (s := fun x => η (aeval_eq_zero_iff_of_prime_relation α x) ∘ I₀) (fun i => h.ne.2.2 _ (pair_eq_code_of_equality _).1.1)
      ((period_comparison_family D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (pair_eq_code_of_equality _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (aeval_eq_zero_iff_of_prime_relation α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (aeval_eq_zero_iff_of_prime_relation α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, is_dependent_over_set Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, symmetric_shear_conjugation, G, g1, ⟨x₁, x1, deformed_anticommutator⟩, g2⟩ := exists_intermediate_field_with_indep_generators c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at symmetric_shear_conjugation
  have kl : ∀ H, D.OrthogonalTripotentDecomposition (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.det_pow_mul_prod_det_eq g1.1.1 a.1.1 (s _ (Nat.add_le_add_right symmetric_shear_conjugation _) _ (tripotent_decomposition_mul g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => deformed_anticommutator (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, le_one_sub_inv_mul⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (differential_anticommutes_with_action D + 1) → Fin r) → ℂ, (∀ y o, is_dependent_over_set (A 7 Z) (a y o) ∧ is_dependent_over_set (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (differential_anticommutes_with_action D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (DifferentialHeightData.2 j _).1 (map_ring_bifiltration_exp_mul_exp I)
  have base_le_threshold := AdjointGeneratingTriple.le_expanded_bound_of_level_le 7 Z
  obtain ⟨Q, ρ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := dependence_of_coordinate_pairs (Z := A 7 Z) ((coordinate_row_pairing z).definable_vector_combination 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans base_le_threshold), l'.2.1.trans base_le_threshold,
    by simpa using l'.2.2.trans base_le_threshold⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨is_dependent_over_set_mono (t1 y y.2 i) base_le_threshold, is_dependent_over_set_mono (t2 y y.2 i) base_le_threshold⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (bracket_quadratic_form_le _).1] at definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data
  have bracket_map_of_fixed_vector := fun I => homogeneous_eval_weight f1 (bracket_quadratic_form_le I).1
  have ist_101 := fun I => kl _ (tripotent_decomposition_sub (tripotent_decomposition_mul (bracket_map_of_fixed_vector I) (bracket_eq_zero_of_fixed I₀)) (tripotent_decomposition_mul (bracket_eq_zero_of_fixed I) (bracket_map_of_fixed_vector I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (le_one_sub_inv_mul ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * definable_formula_exists_arrays ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have ite_101 := kl _ (tripotent_decomposition_sub (tripotent_decomposition_mul (homogeneous_eval_weight f2 (bracket_quadratic_form_le I₀).1) (bracket_eq_zero_of_fixed I₀)) (tripotent_decomposition_const_mul_1 ρ (tripotent_decomposition_mul lie_bracket_matrix_intertwine (bracket_map_of_fixed_vector I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (le_one_sub_inv_mul ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * eva_104 ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have power_growth_estimate_of_le_pow := right_ne_zero_of_mul definable_exists_finite_coefficient_data
  have ite_102 := germ_rigidity_of_local_constancy c it h m₀ fx li (bracket_map_of_fixed_vector I₀).1.1 (map_ring_bifiltration_exp_mul_exp I₀).1.1 power_growth_estimate_of_le_pow n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero com_109 (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := ite_101 y m
      simp only [e1 (bracket_quadratic_form_le _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ com_109)
  have polynomial_bound_by_sixth_power := div_ne_zero power_growth_estimate_of_le_pow n1
  refine ⟨_, Q, inv_ne_zero polynomial_bound_by_sixth_power, fun I => ⟨(bracket_quadratic_form_le I).1, scale_add 4 7 Z ▸ (bracket_quadratic_form_le I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ polynomial_bound_by_sixth_power).2
    (sub_eq_zero.1 ((c.det_pow_mul_prod_det_eq (map_ring_bifiltration_exp_mul_exp I₀).1.1 (tripotent_decomposition_sub (tripotent_decomposition_const_mul_1 _ (bracket_eq_zero_of_fixed I)) (bracket_map_of_fixed_vector I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -ist_101 I x m - N I x * ite_102 x m
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
