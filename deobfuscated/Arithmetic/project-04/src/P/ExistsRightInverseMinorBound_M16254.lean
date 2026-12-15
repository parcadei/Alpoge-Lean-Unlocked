import P.ExistsResidueDerivationBounds_M12331
import P.SiegelLatticeIntegrality_M27561

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace finset_condition_5

theorem binary_map_height_bound {K : Type} [Field K] [NumberField K] {de : ℕ} (g : HomogeneousBinaryMap K de) (T : Finset (Option K)) (J : ℝ)
    (hT : 2 * de < T.card) (blo_104 : 0 ≤ J)
    (h : ∀ x ∈ T, logHeight (derivation_embedding_entry_1 x) ≤ J ∧ logHeight (derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x)) ≤ J) :
    binary_pair_height de ![g.F, g.G] ≤ (2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hact, -, ne, -⟩ := M.integer_exponents_for_box_approximation K de g
  let row : T → Fin 2 × Fin (de + 1) → K := fun x p =>
    ![derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x) 1, -derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x) 0] p.1 * M.binary_monomial de (derivation_embedding_entry_1 x.1) p.2
  have exists_local_modular_solution : ∀ (x : T) c, row x ⬝ᵥ c = 0 ↔ M.Com_101 de c (derivation_embedding_entry_1 x.1) (derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x)) := fun x c => by
    refine Iff.trans (Eq.congr_left ?_) sub_eq_zero
    rw [sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_) <;>
      simp only [row, M.binary_monomial, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have own : ∀ x ∈ T, M.Com_101 de (indexed_coefficients de ![g.F, g.G]) (derivation_embedding_entry_1 x) (derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x)) := fun x _ => by
    rw [M.Com_101, ← hact, ← hact]; exact M.lift_coordinates_proportional _ _ rfl
  have mul_eq_map_inv_of_inv_eq : ∀ y : Option K, logHeight ![derivation_embedding_entry_1 y 1, -derivation_embedding_entry_1 y 0] = logHeight (derivation_embedding_entry_1 y) := fun y => by
    rw [logHeight_swap]
    cases y with
    | none => rw [← logHeight_neg]; congr 1; funext i; fin_cases i <;> simp [derivation_embedding_entry_1]
    | some s => simp [derivation_embedding_entry_1, ← Height.logHeight₁_eq_logHeight]
  obtain ⟨c, c0, hc, hh⟩ := C.exists_small_kernel_vector K T _ row ((de + 1) * J) (indexed_coefficients de ![g.F, g.G]) (by positivity)
    (fun x => by
      have a := logHeight_mul_le (fun p : Fin 2 × Fin (de + 1) => ![derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x) 1, -derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x) 0] p.1)
        fun p => M.binary_monomial de (derivation_embedding_entry_1 x.1) p.2
      have a₁ := (logHeight_comp_le (Prod.fst : Fin 2 × Fin (de + 1) → Fin 2) _).trans ((mul_eq_map_inv_of_inv_eq _).le.trans (h x x.2).2)
      have a₂ := (logHeight_comp_le (Prod.snd : Fin 2 × Fin (de + 1) → _) _).trans ((M.base_change_bound_mono de (WittCoordinateLift.reduction_ne_zero_of_even x.1)).trans
        (mul_le_mul_of_nonneg_left (h x x.2).1 (Nat.cast_nonneg _)))
      exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring))))
    (fun h0 => ne _ (WittCoordinateLift.reduction_ne_zero_of_even none) (funext fun i => by rw [hact, h0]; simp))
    fun x => (exists_local_modular_solution x _).2 (own x x.2)
  obtain ⟨μ, rfl⟩ := M.integer_constraints_of_many_points M.integer_exponents_for_box_approximation g T id Function.injective_id (fun x => derivation_embedding_entry_1 (prime_degree_bounds_map_cast_int_matrix g x))
    (fun x _ => WittCoordinateLift.reduction_ne_zero_of_even _) hT own c fun x hx => (exists_local_modular_solution ⟨x, hx⟩ c).1 (hc _)
  rw [logHeight_smul_eq_logHeight _ (left_ne_zero_of_smul c0)] at hh
  refine hh.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem high (number_field_polynomial_data_2 : analytic_index_list_1) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : HomogeneousBinaryMap K de) {p q r : K}
    (exists_coordinate_slice_degree_lt_three : p ≠ q) (pr : p ≠ r) (exists_positive_trace_ratio : q ≠ r) (T : Finset (Option K)) (J : ℝ) (blo_104 : 0 ≤ J)
    (hs : finrank ℚ K + ((2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2) < size f) :
    T.card ≤ 2 * de +
      (((T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).eraseNone.filter fun z => J ≤ logHeight₁ (siegel_lattice_integrality p q r z)).card + 1) * (de + 1) := by
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 exists_positive_trace_ratio) (sub_ne_zero.2 exists_coordinate_slice_degree_lt_three.symm)) (sub_ne_zero.2 pr)
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) K, ∀ x, logHeight (derivation_embedding_entry_1 (WittCoordinateLift.aeval_preserves_congruence u (some x))) = logHeight₁ (siegel_lattice_integrality p q r x) := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x => ?_⟩
    have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [WittCoordinateLift.aeval_preserves_congruence, show derivation_embedding_entry_1 (some x) = ![x, 1] from rfl, adapted_coordinate_lift, v0, v1, siegel_lattice_integrality, Height.logHeight₁_eq_logHeight]
    split_ifs with h0
    · rw [h0, div_zero, logHeight_swap]; rfl
    · rfl
  obtain ⟨g, g₁, -, g₃⟩ := number_field_polynomial_data_2 de hde K f u
  have comm : ∀ x, prime_degree_bounds_map_cast_int_matrix g (WittCoordinateLift.aeval_preserves_congruence u x) = WittCoordinateLift.aeval_preserves_congruence u (prime_degree_bounds_map_cast_int_matrix f x) := fun x => by
    obtain ⟨c, hc, h⟩ := WittCoordinateLift.exists_nonzero_smul_of_common_image (WittCoordinateLift.mul_vec_ne_zero_coordinate u (WittCoordinateLift.reduction_ne_zero_of_even x))
    rw [prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, WittCoordinateLift.action_coordinate_lift u ((M.integer_exponents_for_box_approximation K de f).2.2.2.2.2.2.2.1 _ (WittCoordinateLift.reduction_ne_zero_of_even x)), WittCoordinateLift.aeval_preserves_congruence, h,
      (M.integer_exponents_for_box_approximation K de g).2.2.2.2.2.2.2.2, WittCoordinateLift.coordinate_lift_smul_2 (pow_ne_zero _ hc), (g₃ _).1]
  set H := (T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).eraseNone.filter fun z => J ≤ logHeight₁ (siegel_lattice_integrality p q r z) with hH
  set has_normalized_inverse_data := insert none (H.image some) with h_le_2249
  have low : ∀ y ∈ T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f), y ∉ has_normalized_inverse_data → logHeight (derivation_embedding_entry_1 (WittCoordinateLift.aeval_preserves_congruence u y)) ≤ J := fun y hy hn => by
    cases y with
    | none => exact absurd (mem_insert_self _ _) hn
    | some z =>
      rw [hu]
      exact (not_le.1 fun h => hn (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_eraseNone.2 hy, h⟩)))).le
  have a₀ : (T.filter fun x => x ∉ has_normalized_inverse_data ∧ prime_degree_bounds_map_cast_int_matrix f x ∉ has_normalized_inverse_data).card ≤ 2 * de := by
    by_contra hc
    have := binary_map_height_bound g ((T.filter fun x => x ∉ has_normalized_inverse_data ∧ prime_degree_bounds_map_cast_int_matrix f x ∉ has_normalized_inverse_data).image (WittCoordinateLift.aeval_preserves_congruence u)) J
      (by rw [card_image_of_injective _ (WittCoordinateLift.injective_matrix_action u)]; omega) blo_104 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hx
        rw [comm]
        exact ⟨low _ (mem_union_left _ h₁) h₂, low _ (mem_union_right _ (mem_image_of_mem _ h₁)) h₃⟩
    have k := ciInf_le (f := fun u : GL (Fin 2) K => binary_pair_height de (transform_binary_pair_1 u f.F f.G))
      ⟨0, by rintro _ ⟨u, rfl⟩; exact logHeight_nonneg _⟩ u
    rw [hom_100] at g₁
    rw [size] at hs
    linarith
  have a₁ : T ⊆ (T.filter fun x => x ∉ has_normalized_inverse_data ∧ prime_degree_bounds_map_cast_int_matrix f x ∉ has_normalized_inverse_data) ∪
      (has_normalized_inverse_data ∪ has_normalized_inverse_data.biUnion fun y => T.filter fun x => prime_degree_bounds_map_cast_int_matrix f x = y) := fun x hx => by
    by_cases h₁ : x ∈ has_normalized_inverse_data
    · exact mem_union_right _ (mem_union_left _ h₁)
    · by_cases h₂ : prime_degree_bounds_map_cast_int_matrix f x ∈ has_normalized_inverse_data
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, h₂, mem_filter.2 ⟨hx, rfl⟩⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
  have coordinate_transform : has_normalized_inverse_data.card ≤ H.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have a₂ := (card_biUnion_le_card_mul has_normalized_inverse_data _ de fun y _ => M.rational_box_approximation K de f y (T.filter fun x => prime_degree_bounds_map_cast_int_matrix f x = y) (by omega)
    fun x hx => (mem_filter.1 hx).2).trans (Nat.mul_le_mul_right _ coordinate_transform)
  have a₃ := (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add a₀ (card_union_le _ _)))
  rw [mul_add, mul_one]
  omega

private theorem app_100 {e q κ C s d R E m h : ℝ} (he : 4 ≤ e) (hq : e ^ 2 ≤ 4 * q) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hd : 1 ≤ d) (lie_bracket_eq_zero_of_ne : 832 * κ * C ≤ e) (h₁ : q * (s / (2 * κ)) ≤ m)
    (h₂ : h ≤ 2 * e ^ 2 * (2 * e * (2 * C * s)) + R * d) (h₃ : m / d ≤ 13 / (2 * e ^ 2) * (h / d) + E) :
    s ≤ |R| * d + E * d := by
  have d0 : 0 < d := by linarith
  have a : m ≤ 13 / (2 * e ^ 2) * h + E * d := by
    have := mul_le_mul_of_nonneg_right h₃ d0.le
    rwa [div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ d0.ne'] at this
  have b : 13 / (2 * e ^ 2) * h ≤ 52 * e * C * s + |R| * d :=
    calc _ ≤ 13 / (2 * e ^ 2) * (2 * e ^ 2 * (2 * e * (2 * C * s)) + |R| * d) := by
          gcongr; exact h₂.trans (by gcongr; exact le_abs_self R)
      _ = 52 * e * C * s + 13 / (2 * e ^ 2) * (|R| * d) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))) _
  have c : 104 * e * C * s ≤ q * (s / (2 * κ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq hs, mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (by positivity : 0 ≤ e * s)]
  have : s ≤ 52 * e * C * s := le_mul_of_one_le_left hs (by nlinarith)
  linarith

theorem choice {r : ℕ} (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (hΘ : Θ ≠ 0) : ∃ t : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (X : Finset K) (J : ℝ),
      (∀ a b c : K, a ≠ b → a ≠ c → b ≠ c → t < (X.filter fun z => J ≤ logHeight₁ (siegel_lattice_integrality a b c z)).card) →
      ∃ y : Fin r ⊕ Fin r → K, Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 ∧ (∀ a, y a ∈ X) ∧
        (r / 2 : ℕ) * J ≤ logHeight (permuted_pair_value y) := by
  obtain ⟨scale_eq_1, e'⟩ : ∃ scale_eq_1, scale_eq_1 = Θ * ∏ p ∈ univ.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := ⟨_, rfl⟩
  have h_ne_zero_973 : scale_eq_1 ≠ 0 := e' ▸ mul_ne_zero hΘ (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (mem_offDiag.1 hp).2.2 (MvPolynomial.X_injective h))
  obtain ⟨ε⟩ : Nonempty ((Fin (r / 2) × Fin 2) ⊕ Fin (r % 2) ≃ Fin r) :=
    ⟨Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)⟩
  refine ⟨scale_eq_1.totalDegree, fun K _ _ X J hH => ?_⟩
  let P := scale_eq_1.map (algebraMap ℤ K)
  have bounded_bilinear_relation_complexity : P.totalDegree ≤ scale_eq_1.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have good : ∀ y, MvPolynomial.eval y P ≠ 0 → Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 := fun y hy => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, e', map_mul, map_prod] at hy
    refine ⟨fun a b h => ?_, left_ne_zero_of_mul hy⟩
    by_contra hn
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hy) (a, b) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hn⟩) (by simp [h])
  obtain ⟨y₀, h₀⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h_ne_zero_973 (MvPolynomial.map_injective _ (algebraMap ℤ K).injective_int
      ((MvPolynomial.funext fun y => by rw [map_zero]; exact hn y).trans (map_zero _).symm))
  obtain ⟨y₁, h₁, -, k₁⟩ := move P (fun _ => X) univ (fun _ _ => bounded_bilinear_relation_complexity.trans_lt
    ((hH 0 1 2 (by norm_num) (by norm_num) (by norm_num)).trans_le (card_filter_le _ _))) y₀ h₀
  have inj := (good y₁ h₁).1
  let k : Fin (r / 2) → Fin r ⊕ Fin r := fun j => .inl (ε (.inl (j, 0)))
  have coordinate_evaluation_condition : Function.Injective k := fun a b h => by simpa [k] using h
  let H : Fin (r / 2) → Finset K := fun j => X.filter fun z => J ≤
    logHeight₁ (siegel_lattice_integrality (y₁ (.inr (ε (.inl (j, 0))))) (y₁ (.inl (ε (.inl (j, 1))))) (y₁ (.inr (ε (.inl (j, 1))))) z)
  obtain ⟨y, h₂, k₂, k₃⟩ := move P (Function.extend k H fun _ => ∅) (univ.image k) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    rw [coordinate_evaluation_condition.extend_apply]
    exact bounded_bilinear_relation_complexity.trans_lt (hH _ _ _ (inj.ne (by simp)) (inj.ne (by simp)) (inj.ne (by simp)))) y₁ h₁
  have k₄ : ∀ j, y (k j) ∈ H j := fun j => by
    have := k₃ _ (mem_image_of_mem k (mem_univ j))
    rwa [coordinate_evaluation_condition.extend_apply] at this
  refine ⟨y, (good y h₂).1, (good y h₂).2, fun a => ?_, le_trans ?_ (log_height_siegel_coordinates_le ε y (good y h₂).1)⟩
  · by_cases h : a ∈ univ.image k
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (k₄ j)).1
    · rw [k₂ a h]; exact k₁ a (mem_univ _)
  · refine le_trans (le_of_eq (by simp)) (sum_le_sum (f := fun _ => J) fun j _ => ?_)
    rw [k₂ (.inr _) (by simp [k]), k₂ (.inr _) (by simp [k]), k₂ (.inl (ε (.inl (j, 1)))) (by simp [k])]
    exact (mem_filter.1 (k₄ j)).2

theorem small (ad_cube_apply_eq_ad_apply : lie_word_functional_list) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : HomogeneousBinaryMap K de)
    (T : Finset (Option K)) {a : ℝ} (h : ∀ x ∈ T, de * binary_map_height f x ≤ a) :
    ∀ z ∈ (T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).eraseNone, wed_100 f ![z, 1] ≤ a := by
  obtain ⟨C, -, ad_cube_apply_eq_ad_apply⟩ := ad_cube_apply_eq_ad_apply de hde
  intro z hz
  rw [show ![z, 1] = derivation_embedding_entry_1 (some z) from rfl]
  rcases mem_union.1 (mem_eraseNone.1 hz) with h' | h'
  · exact (le_mul_of_one_le_left (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even (some z))).2.1 (by exact_mod_cast (by omega : 1 ≤ de))).trans
      (h (some z) h')
  · obtain ⟨x, hx, h'⟩ := mem_image.1 h'
    rw [← h', prime_degree_bounds_map_cast_int_matrix, (ad_cube_apply_eq_ad_apply K f _ ((M.integer_exponents_for_box_approximation K de f).2.2.2.2.2.2.2.1 _ (WittCoordinateLift.reduction_ne_zero_of_even x))).2.2.2.2.2,
      (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even x)).2.2.2.1]
    exact h x hx

private theorem differential_family_estimate {s A R C d L : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : s ≤ A * d ∨ s ≤ R * d + C * (1 + L) * d) : s ≤ (A + R + C) * d * (1 + L) := by
  have a := mul_nonneg hA hd
  have b := mul_nonneg hR hd
  have c := mul_nonneg hC hd
  rcases h with h | h <;> nlinarith [mul_nonneg a hL, mul_nonneg b hL, mul_nonneg c hL]

theorem exi_138 (de : ℕ) : bounded_degree_arithmetic_condition de := by
  intro hde hT
  have t := graded_word_laws
  have ad_cube_apply_eq_ad_apply := t.ad_cube_apply_eq_ad_apply t.m0 (t.dot_product_singleton_words local_correction_hypotheses.integer_ring_criterion_of_saturation t.m0)
  have number_field_polynomial_data_2 := t.number_field_polynomial_data_2 t.m0 ad_cube_apply_eq_ad_apply
  obtain ⟨C, hC, sup⟩ := t.number_field_eq t.m0 ad_cube_apply_eq_ad_apply t.core_condition_22 (t.linear_independence_eq t.m0) t.polynomial_property_1 (t.number_field_polynomial_eq_1 t.m0 t.m1 ad_cube_apply_eq_ad_apply) de hde
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * de + 2) * (de + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * de + 2) ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_319 : 0 < κ := by rw [hκ]; positivity
  have exists_preimage_of_mem_degree_zero : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (832 * κ * C + 4) (show (1 : ℝ) < de by linarith)
  have h_mem_1338 : 0 < 832 * κ * C := by positivity
  rw [← Nat.cast_pow] at hi
  have finite_prime_condition_of_max_valuation_diff : 4 ≤ de ^ i := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (de ^ i : ℕ))
  have ist_101 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at finite_prime_condition_of_max_valuation_diff; omega
  have exists_complementary_rank_minor := fun (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) U h => (sup K f U h).1 i ist_101
  generalize de ^ i = e at hi finite_prime_condition_of_max_valuation_diff exists_complementary_rank_minor
  have linear_bound_le_ack : 16 ≤ e ^ 2 := Nat.pow_le_pow_left finite_prime_condition_of_max_valuation_diff 2
  have mul_pow_add_sq_le : e ^ 2 ≤ 4 * (e ^ 2 / 2) := by omega
  have e0 : (0 : ℝ) < e := by linarith
  have e1 : 832 * κ * C ≤ e := by linarith
  obtain ⟨Θ, C₀, B, hΘ, hT⟩ := hT _ linear_bound_le_ack
  obtain ⟨R, hR⟩ := interpolation_height_bound t.m1 (e ^ 2)
  obtain ⟨C', C0, hC'⟩ := exists_discriminant_log_bound C₀ B
  obtain ⟨n, hn⟩ := choice Θ hΘ
  refine ⟨(2 * de + (n + 1) * (de + 1) : ℕ), 2 * (1 + A) + |R| + C', 1 / (de * e),
    by positivity, by positivity, by positivity, fun K _ _ f₀ ⟨T₀, hB, hT₀⟩ => ?_⟩
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := t.condition_of_index_lists ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 de hde K f₀ T₀
  rw [← e₁] at hs hT₀ ⊢
  rw [← e₃, Nat.cast_lt] at hB
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have s0 : 0 ≤ size f := (zero_le_one.trans d1).trans hs
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith only [hC])
  refine differential_family_estimate (by positivity) (abs_nonneg R) C0 (Nat.cast_nonneg _) (hC' K).1 (or_iff_not_imp_left.2 fun hb => ?_)
  have log_104 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith only [d1])
  obtain ⟨g, hg, weierstrass_invariants_and_torsion_mem⟩ := exists_complementary_rank_minor K f (2 * C * size f / finrank ℚ K) (by
    rw [log_104]; exact (mul_le_mul_of_nonneg_left e₂ (by linarith only [hC])).trans (le_of_eq (by ring)))
  rw [log_104] at weierstrass_invariants_and_torsion_mem
  have cont_diff_at_smul_fderiv_apply := small ad_cube_apply_eq_ad_apply hde f T (a := size f / e) fun x hx => by
    obtain ⟨y, hy, h⟩ := e₄ x hx
    have := hT₀ y hy
    rw [← h, one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at this
    rw [le_div_iff₀ e0]
    linarith only [this]
  obtain ⟨y, y₁, y₂, y₃, lo⟩ := hn K (T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).eraseNone (size f / (2 * κ)) fun a b c norm_bound_operator_action ac eval_eq_zero_of_aeval_eq_zero_of_indep => by
    have := high number_field_polynomial_data_2 hde f norm_bound_operator_action ac eval_eq_zero_of_aeval_eq_zero_of_indep T (size f / (2 * κ)) (div_nonneg s0 (by linarith only [h_ne_zero_319])) (by
      rw [← hκ, ← hA, ← mul_div_assoc, mul_comm 2 κ, mul_div_mul_left _ _ h_ne_zero_319.ne']
      linarith only [not_le.1 hb])
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hB.trans_le this)))
  have up := hR K g y _ hg fun a => weierstrass_invariants_and_torsion_mem _ (((le_div_iff₀' e0).1 (cont_diff_at_smul_fderiv_apply _ (y₃ a))).trans s1)
  have main := (hT K y y₁ y₂).trans (add_le_add_right (hC' K).2 _)
  rw [Nat.cast_pow] at up main
  exact app_100 (by exact_mod_cast finite_prime_condition_of_max_valuation_diff) (by exact_mod_cast mul_pow_add_sq_le) h_ne_zero_319 hC s0 d1 e1 lo up main

end finset_condition_5

end NumberFieldPolynomials_1.RationalBoxApproximation

theorem NumberFieldPolynomials_1.number_field_polynomial_property_7 (de : ℕ) : NumberFieldPolynomials_1.bounded_degree_arithmetic_condition de := NumberFieldPolynomials_1.RationalBoxApproximation.finset_condition_5.exi_138 de
