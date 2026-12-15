import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.FieldAdjoin

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_product_linear_factors (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = exists_real_invertible_intertwiner X b := by
  simp [exists_real_invertible_intertwiner, map_prod]

variable [IsCurveFunctionField k K]

theorem frame_section_order_lower_bound (hC : Bou_101) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : Place_1 k K) :
    y.finrank_le_sum_local_contributions (-(2 * X.K y)) η := by
  have h := (hC.algebraic_extension_condition_1 k K _ η).mp hη y
  simpa [Frame.R] using h

theorem regular_prod_and_val (hC : Bou_101) (y : Place_1 k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.finrank_le_sum_local_contributions 0 (f i)) : y.finrank_le_sum_local_contributions 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.constant_regular_at_place hC.field_algebra_condition (1 : k), by simpa using y.val_100 hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hj' ih1, ?_⟩
    rw [y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hj' ih1, ih2]

theorem regular_sub_constant (hC : Bou_101) (X : Frame k K) (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) (a : k) :
    y.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K a) :=
  y.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hy (y.constant_regular_at_place hC.field_algebra_condition a)

theorem local_bound_mul_product_sq (hC : Bou_101) (hO : ideal_growth_bound) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0) (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) :
    y.finrank_le_sum_local_contributions 0 (η * exists_real_invertible_intertwiner X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (y.val X.x)) := y.vanishing_order_sub_value hC hy
  obtain ⟨-, -, hK, h_loc_21352, -⟩ := (hy' y).2 (y.val X.x) h1
  have h_loc_12808 := frame_section_order_lower_bound hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : exists_real_invertible_intertwiner X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.finrank_le_sum_local_contributions (y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have h_mem_588 := (regular_prod_and_val hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => regular_sub_constant hC X y hy (b j)).1
    have h_loc_11417 := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 he h_mem_588
    rw [← hsplit] at h_loc_11417
    have h_loc_734 := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_loc_11417 h_loc_11417
    rw [← pow_two] at h_loc_734
    have szp_100 := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_loc_12808 h_loc_734
    rw [hK, ← hi] at szp_100
    exact y.place_order_antitone (by omega) szp_100
  · have hK0 := h_loc_21352 hc
    rw [hK0] at h_loc_12808
    have h_loc_11417 : y.finrank_le_sum_local_contributions 0 (exists_real_invertible_intertwiner X b) := (regular_prod_and_val hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => regular_sub_constant hC X y hy (b j)).1
    have h_loc_734 := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_loc_11417 h_loc_11417
    rw [← pow_two] at h_loc_734
    simpa using y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_loc_12808 h_loc_734

theorem value_at_simple_parameter (hC : Bou_101) (hO : ideal_growth_bound) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : Place_1 k K)
    (hy : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)) :
    y.val (η * exists_real_invertible_intertwiner X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, h_loc_21352, -⟩ := (hy' y).2 c hy
  have h_loc_12808 := frame_section_order_lower_bound hC X hη y
  rw [h_loc_21352 hc] at h_loc_12808
  have hlt_103 : y.finrank_le_sum_local_contributions 0 η := by simpa using h_loc_12808
  obtain ⟨hd, h_loc_17015⟩ : y.finrank_le_sum_local_contributions 0 (exists_real_invertible_intertwiner X b) ∧ y.val (exists_real_invertible_intertwiner X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    regular_prod_and_val hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => regular_sub_constant hC X y hx (b j)
  have h_loc_11625 : y.val (exists_real_invertible_intertwiner X b) = ∏ j, (c - b j) := by
    rw [h_loc_17015]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.val_sub_1 hC hx (y.constant_regular_at_place hC.field_algebra_condition (b j)), hxv,
      y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  rw [y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hlt_103 (y.place_condition_pow hC hd 2),
    y.valuation_bound_of_curve_expansion hC hd, h_loc_11625]

theorem clear_denominators_interpolation {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem eval_interpolation_at_node {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (exists_valuation_extension_adjoin b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [exists_valuation_extension_adjoin, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem prime_specialization_of_uniformizer (hC : Bou_101) (hO : ideal_growth_bound) (h_loc_6248 : comap_polynomial_nat_degree_bound) (h_loc_11000 : comap_polynomial_eval_place_sum) (hRS : place_sum_eq_residue_sum)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0) :
    frame_function_condition X (η * exists_real_invertible_intertwiner X b) ∧
      trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b) = exists_valuation_extension_adjoin b (fun i => derivation_residue_set X (b i) η) ∧
      trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b ^ 2) = exists_valuation_extension_adjoin b (fun i => derivation_residue_set X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, exi_114 X b u η = ∑ i, u i * derivation_residue_set X (b i) η := by
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => derivation_residue_set X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 (η * exists_real_invertible_intertwiner X b ^ 2) :=
    local_bound_mul_product_sq hC hO X b hB hη
  have key : trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b ^ 2) = exists_valuation_extension_adjoin b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b ^ 2)).eval c = (exists_valuation_extension_adjoin b r * P).eval c
    rw [h_loc_11000 k K X s b hB _ hreg c hc']
    have pairing_sub_left : (∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val (η * exists_real_invertible_intertwiner X b ^ 2)) =
        ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => value_at_simple_parameter hC hO X b hB hη hc' y hy
    rw [pairing_sub_left]
    have hm : (∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), clear_denominators_interpolation b r hc']
    simp [hP, exists_valuation_extension_adjoin, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = exists_real_invertible_intertwiner X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, aeval_product_linear_factors]
  have has_matrix_derivative_at_ratio : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have h_loc_1088 : frame_function_condition X (η * exists_real_invertible_intertwiner X b ^ 2) := (h_loc_6248 k K X _ hreg).1
  have h_loc_17044 : Algebra.trace k⟮X.x⟯ K (η * exists_real_invertible_intertwiner X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * exists_real_invertible_intertwiner X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have h_loc_4509 : Algebra.trace k⟮X.x⟯ K (η * exists_real_invertible_intertwiner X b) = aeval (AdjoinSimple.gen k X.x) (exists_valuation_extension_adjoin b r) := by
    have h := h_loc_1088
    rw [frame_function_condition, key, map_mul, h_loc_17044] at h
    apply mul_left_cancel₀ has_matrix_derivative_at_ratio
    rw [← h, mul_comm]
  have h_loc_3671 : frame_function_condition X (η * exists_real_invertible_intertwiner X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * exists_real_invertible_intertwiner X b)) ⟨exists_valuation_extension_adjoin b r, h_loc_4509.symm⟩
  have h_loc_7109 : trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b) = exists_valuation_extension_adjoin b r := hinj (by rw [h_loc_3671, h_loc_4509])
  refine ⟨h_loc_3671, h_loc_7109, key, fun u => ?_⟩
  simp only [exi_114, h_loc_7109]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [eval_interpolation_at_node, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end w_arith.ValuedFieldExtensions_5.Val.FieldAdjoin

namespace w_arith.ValuedFieldExtensions_5.Val

theorem multivariate_polynomial_reduction : inner_product_ring_action_of_polynomial_charts := by
  intro hC hO h_loc_6248 h_loc_11000 hRS k K _ _ _ _ X s b hB η hη
  exact FieldAdjoin.prime_specialization_of_uniformizer hC hO h_loc_6248 h_loc_11000 hRS X b hB hη

end w_arith.ValuedFieldExtensions_5.Val
