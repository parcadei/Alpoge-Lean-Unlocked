import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace number_field_absolute_value_law_holds

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem order_sub_const_iff (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (Q : Place_1 k K) {a : K} (ha : a ≠ 0) :
    Q.finrank_le_sum_local_contributions 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.filtration_iff_le_valuation ha, Q.filtration_iff_le_valuation ha, Q.filtration_iff_le_valuation (inv_ne_zero ha),
    Q.valuation_exponent_inv_3 hM ha]
  omega

theorem order_prod_ge_card_mul (hM : intermediate_field_polynomial_condition_52) (Q : Place_1 k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.finrank_le_sum_local_contributions 0 (f i)) : Q.finrank_le_sum_local_contributions 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.neighborhood_condition_prod hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.place_bound_const_mul hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem local_bound_pow (hM : intermediate_field_polynomial_condition_52) (Q : Place_1 k K) {n : ℤ} {a : K} (ha : Q.finrank_le_sum_local_contributions n a) (m : ℕ) :
    Q.finrank_le_sum_local_contributions (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.neighborhood_condition_prod hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.place_bound_const_mul hM ih ha
    convert this using 1
    push_cast
    ring

theorem order_pos_pow (hM : intermediate_field_polynomial_condition_52) (Q : Place_1 k K) {a : K} (ha : Q.finrank_le_sum_local_contributions 1 a) {m : ℕ} (hm : 0 < m) :
    Q.finrank_le_sum_local_contributions 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.place_order_antitone (by linarith) (local_bound_pow hM Q ha m)

theorem exists_nonzero_homogeneous_solution (int_109 : finite_place_support) (hD : principal_divisor_degree_eq_zero) (hP : intermediate_field_polynomial_condition_13) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : Place_1 k K, Q.finrank_le_sum_local_contributions 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : Place_1 k K, Q.valuation_pow_degree_le_of_total_degree_le a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.filtration_iff_le_valuation ha0).2 (by omega)⟩
  obtain ⟨hfin, h_loc_23654⟩ := hP k K a ha
  have exists_weighted_homogeneous_monic_relation := hD k K a ha0
  have h1 : (IntermediateFieldIndependence_2.hol_100 k a).divisor_degree_1 = -(IntermediateFieldIndependence_2.hol_100 k a).finrank_adjoin_le_card_of_galois_labels := by
    unfold IntermediateFieldIndependence_2.CartierDivisor.divisor_degree_1 IntermediateFieldIndependence_2.CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [holomorphic_order_eq_valuation_exponent int_109 ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem order_pos_at_special_fiber (hC : Bou_101) (hV : Val.EquivariantRadialContraction) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : PolynomialIdentityWitness X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (b l))) : y.finrank_le_sum_local_contributions 1 (φ * exists_real_invertible_intertwiner X b ^ w) := by
  obtain ⟨trace_bound_of_entry_bounds, -, -, -, hO⟩ := hV.relation_of_nonmembership k K X s b hB
  obtain ⟨-, -, hK, -, h_mem_592⟩ := (hO y).2 (b l) hy
  have h_loc_4094 := (hC.algebraic_extension_condition_1 k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h_loc_4094
  rw [hK] at h_loc_4094
  have eva_108 : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply trace_bound_of_entry_bounds
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b l)) := (y.filtration_iff_le_valuation eva_108).1 hy
  have h_loc_11417 : exists_real_invertible_intertwiner X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.finrank_le_sum_local_contributions (y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b l))) (exists_real_invertible_intertwiner X b) := by
    rw [h_loc_11417]
    have := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (Or.inr le_rfl : y.finrank_le_sum_local_contributions (y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b l))) _)
      (order_prod_ge_card_mul hC.intermediate_field_polynomial_condition_holds_6 y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (h_mem_592 (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_loc_4094 (local_bound_pow hC.intermediate_field_polynomial_condition_holds_6 y hd w)
  refine y.place_order_antitone ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have h_loc_16034 : -((w : ℤ) * (y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b l)) = w := by ring
  omega

end number_field_absolute_value_law_holds

theorem number_field_absolute_value_law_holds : number_field_absolute_value_law := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨trace_bound_of_entry_bounds, hfd, -, -, -⟩ := hV.relation_of_nonmembership base_field K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin base_field {X.x}) K := hfd
  have h_ne_145 : IntermediateField.adjoin base_field {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin base_field {X.x} :=
      IntermediateField.mem_adjoin_simple_self base_field X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact trace_bound_of_entry_bounds (hc ▸ isAlgebraic_algebraMap c)
  have : IsCurveFunctionField base_field (IntermediateField.adjoin base_field {X.x}) :=
    (hC.integer_intermediate_condition base_field K _ h_ne_145).1
  have ha0 : ∀ c : base_field, X.x - algebraMap base_field K (b l) ≠ algebraMap base_field K c := by
    intro c hc
    apply trace_bound_of_entry_bounds
    have : X.x = algebraMap base_field K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap base_field K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := number_field_absolute_value_law_holds.exists_nonzero_homogeneous_solution hC.algebraic_relation hC.algebra_condition_12 hC.divisor_degree_1 ha0
  let g := IntermediateField.AdjoinSimple.gen base_field X.x
  let u : IntermediateField.adjoin base_field {X.x} := g - algebraMap base_field _ (b l)
  have hu : algebraMap (IntermediateField.adjoin base_field {X.x}) K u =
      X.x - algebraMap base_field K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.rank_preserving_evaluation_bound (IntermediateField.adjoin base_field {X.x})
  have h_loc_25165 := (number_field_absolute_value_law_holds.order_sub_const_iff hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition_4 Q hane).1 hQ
  have over_object : ∀ Q' : Place_1 base_field K, Q'.rank_preserving_evaluation_bound (IntermediateField.adjoin base_field {X.x}) = P →
      Q'.finrank_le_sum_local_contributions 1 (X.x - algebraMap base_field K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin base_field {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.rank_preserving_evaluation_bound (IntermediateField.adjoin base_field {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, Place_1.rank_preserving_evaluation_bound, ValuationSubring.mem_comap] using this
    rw [number_field_absolute_value_law_holds.order_sub_const_iff hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition_4 Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact h_loc_25165
  have h_mem_1873 : P.finrank_le_sum_local_contributions 1 u := by
    rw [number_field_absolute_value_law_holds.order_sub_const_iff hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition_4 P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, Place_1.rank_preserving_evaluation_bound, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, Place_1.rank_preserving_evaluation_bound, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact h_loc_25165
  have hψ : ∀ Q' : Place_1 base_field K, Q'.rank_preserving_evaluation_bound (IntermediateField.adjoin base_field {X.x}) = P →
      Q'.finrank_le_sum_local_contributions 1 ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) := fun Q' h =>
    number_field_absolute_value_law_holds.order_pos_pow hC.intermediate_field_polynomial_condition_holds_6 Q'
      (number_field_absolute_value_law_holds.order_pos_at_special_fiber hC hV X b hB hw hφ l Q' (over_object Q' h)) hi
  have com_102 : ∀ Q' : Place_1 base_field K, Q'.rank_preserving_evaluation_bound (IntermediateField.adjoin base_field {X.x}) = P →
      Q'.val ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, h_loc_16179, height_bound_prod⟩ := hC.finite_set_condition_8 base_field (IntermediateField.adjoin base_field {X.x}) K P
    ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) (fun Q' h => Q'.place_order_antitone (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin base_field {X.x}) K := Module.finrank_pos
  have log_height_nat_cast_le_finrank_mul : (LinearMap.mulLeft (IntermediateField.adjoin base_field {X.x})
      ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin base_field {X.x}) K := LinearMap.charpoly_natDegree _
  have h_monic_17 := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin base_field {X.x})
      ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i))) ^
      Q'.exists_integral_tuple_nonvanishing (IntermediateField.adjoin base_field {X.x}) =
      (Polynomial.X : base_field[X]) ^ ∑ Q' ∈ S, Q'.exists_integral_tuple_nonvanishing (IntermediateField.adjoin base_field {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [com_102 Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at height_bound_prod
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin base_field {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin base_field {X.x})
        ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : base_field[X]) ^
        ∑ Q' ∈ S, Q'.exists_integral_tuple_nonvanishing (IntermediateField.adjoin base_field {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : base_field[X] => p.coeff j) height_bound_prod
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, log_height_nat_cast_le_finrank_mul] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := co_mul_vec_eq_map_of_real_mul_vec _ le_rfl
  rw [← log_height_nat_cast_le_finrank_mul, h_monic_17.coeff_natDegree, log_height_nat_cast_le_finrank_mul, Polynomial.coeff_X_pow] at htop
  have bounded_field_representation_one : P.val (1 : IntermediateField.adjoin base_field {X.x}) = 1 := by
    have := P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (1 : base_field)
    rwa [map_one] at this
  rw [bounded_field_representation_one] at htop
  have hm : Module.finrank (IntermediateField.adjoin base_field {X.x}) K =
      ∑ Q' ∈ S, Q'.exists_integral_tuple_nonvanishing (IntermediateField.adjoin base_field {X.x}) := by
    by_contra eva_108
    rw [ite_eq_right eva_108] at htop
    exact one_ne_zero htop
  have hsub := co_mul_vec_eq_map_of_real_mul_vec (Module.finrank (IntermediateField.adjoin base_field {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin base_field {X.x}) K ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin base_field {X.x})
        ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin base_field {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin base_field {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.sub_residue_mem_next hC.field_extension_condition_31
    (h_loc_16179 (Module.finrank (IntermediateField.adjoin base_field {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have h_loc_4509 : P.finrank_le_sum_local_contributions 1 (Algebra.trace (IntermediateField.adjoin base_field {X.x}) K
      ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 hc1
  have h_loc_14198 := (hV.extend_atlas_at_index base_field K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) -
      algebraMap base_field _ ((trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have h_loc_23712 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.field_algebra_condition_4 base_field _ P u).2 (P.place_order_antitone (by norm_num) h_mem_1873)
    have : g = u + algebraMap base_field _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.coefficient_map_eq (b l))
  have h_monic_15 : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.coefficient_map_eq _) (pow_mem h_loc_23712 _)
  have h_loc_11512 : P.finrank_le_sum_local_contributions 1 (u * Polynomial.aeval g q) := by
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h_mem_1873 ((hC.field_algebra_condition_4 base_field _ P _).1 h_monic_15)
    rwa [add_zero] at this
  rw [← hrel] at h_loc_11512
  have h_loc_1777 : Polynomial.aeval g (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin base_field {X.x}) K ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) := h_loc_14198
  rw [h_loc_1777] at h_loc_11512
  have hfin := P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h_loc_4509 h_loc_11512
  rw [sub_sub_cancel] at hfin
  exact P.constant_eq_zero_of_vanishing hC.field_algebra_condition hfin

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
