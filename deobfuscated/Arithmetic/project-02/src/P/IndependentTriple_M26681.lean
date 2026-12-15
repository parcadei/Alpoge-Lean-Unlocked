import P.FiniteSetWithZeroAndFinset_M01546
import P.ValuationEqExpNegOrder_M32220
import P.ValuationPolynomialConditionHolds_M94283
import P.DivisorPolynomialCriterion_M44185
import P.PlaceValZero_M21179

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2

namespace ApproximateInvariantBounds

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IndependentTriple (V : Submodule k F) (D : CartierDivisor k F) : Prop :=
  V ≤ galois_double_theta_translate k D ∧ ∀ P : Place_1 k F, ∃ s ∈ V, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s + D P = 0

theorem divisor_sub_point_le (A : CartierDivisor k F) (P : Place_1 k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [IsCurveFunctionField k F]

theorem degree_sub_point (A : CartierDivisor k F) (P : Place_1 k F) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (A - Finsupp.single P 1) = A.finrank_adjoin_le_card_of_galois_labels - 1 := by
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem adjoint_bound_mono {A B : CartierDivisor k F} (h : A ≤ B) : A.finrank_adjoin_le_card_of_galois_labels ≤ B.finrank_adjoin_le_card_of_galois_labels := by
  have : 0 ≤ CartierDivisor.finrank_adjoin_le_card_of_galois_labels (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1] at this
  omega

variable (cl : Bou_101)
include cl

theorem degree_nonneg_of_effective {A : CartierDivisor k F} (h : galois_double_theta_translate k A ≠ ⊥) : 0 ≤ A.finrank_adjoin_le_card_of_galois_labels :=
  not_lt.mp fun h' => h (cl.field_algebra_compatibility k F A h')

theorem not_mem_lower_divisor_iff {A : CartierDivisor k F} {P : Place_1 k F} {s : F} (h : s ∈ galois_double_theta_translate k A) :
    s ∉ galois_double_theta_translate k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 := by
  classical
  rw [cl.algebraic_extension_condition_1] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.filtration_iff_le_valuation s0).mp (h Q)
    rw [Q.filtration_iff_le_valuation s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.filtration_iff_le_valuation s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem exists_independent_triple_le {V : Submodule k F} (hV : V ≠ ⊥) {A : CartierDivisor k F} (h : V ≤ galois_double_theta_translate k A) : ∃ D ≤ A, IndependentTriple V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.finrank_adjoin_le_card_of_galois_labels < n := ⟨A.finrank_adjoin_le_card_of_galois_labels.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (degree_nonneg_of_effective cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ galois_double_theta_translate k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [degree_sub_point]; omega)
      exact ⟨D, h1.trans (divisor_sub_point_le A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (not_mem_lower_divisor_iff cl (h s1)).mp s2⟩

theorem finrank_divisor_space_mono {A B : CartierDivisor k F} (h : A ≤ B) : finrank k (galois_double_theta_translate k A) ≤ finrank k (galois_double_theta_translate k B) :=
  have := cl.field_algebra_condition_18 k F B
  Submodule.finrank_mono (theta_translate_mono cl.algebraic_extension_condition_1 h)

theorem section_space_ne_bot_iff_finrank_pos {A : CartierDivisor k F} : galois_double_theta_translate k A ≠ ⊥ ↔ 0 < finrank k (galois_double_theta_translate k A) := by
  have := cl.field_algebra_condition_18 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem exists_section_exact_order {A : CartierDivisor k F} {P : Place_1 k F} : finrank k (galois_double_theta_translate k (A - Finsupp.single P 1)) < finrank k (galois_double_theta_translate k A) ↔
    ∃ s ∈ galois_double_theta_translate k A, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 := by
  have := cl.field_algebra_condition_18 k F A
  have := cl.field_algebra_condition_18 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (not_mem_lower_divisor_iff cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (theta_translate_mono cl.algebraic_extension_condition_1 (divisor_sub_point_le A P)) fun e => (not_mem_lower_divisor_iff cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem mul_mem_of_add_weights {A B : CartierDivisor k F} {s t : F} (hs : s ∈ galois_double_theta_translate k A) (ht : t ∈ galois_double_theta_translate k B) : s * t ∈ galois_double_theta_translate k (A + B) :=
  ((ValuationIntegralityCriterion.valuation_polynomial_condition_holds cl k F X).2 A).2.1 B s hs t ht

theorem finrank_le_sub_place_add_one (A : CartierDivisor k F) (P : Place_1 k F) :
    finrank k (galois_double_theta_translate k A) ≤ finrank k (galois_double_theta_translate k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.chart_compatibility k F X A
  have h2 := cl.chart_compatibility k F X (A - Finsupp.single P 1)
  have h3 := finrank_divisor_space_mono cl (sub_le_sub_left (divisor_sub_point_le A P) X.K)
  rw [degree_sub_point] at h2
  omega

theorem finrank_translate_le_add_one {A B : CartierDivisor k F} (hA : 0 < finrank k (galois_double_theta_translate k A)) (hB : 0 < finrank k (galois_double_theta_translate k B)) :
    finrank k (galois_double_theta_translate k A) + finrank k (galois_double_theta_translate k B) ≤ finrank k (galois_double_theta_translate k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.finrank_adjoin_le_card_of_galois_labels + B.finrank_adjoin_le_card_of_galois_labels < n := ⟨(A.finrank_adjoin_le_card_of_galois_labels + B.finrank_adjoin_le_card_of_galois_labels).toNat + 1, by omega⟩
  have := cl.algebraic_field_condition_1 k F
  obtain ⟨P⟩ : Nonempty (Place_1 k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := degree_nonneg_of_effective cl ((section_space_ne_bot_iff_finrank_pos cl).mpr hA)
    have := degree_nonneg_of_effective cl ((section_space_ne_bot_iff_finrank_pos cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [degree_sub_point]; omega)
    have evr_100 := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [degree_sub_point]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at evr_100
    have a2 := finrank_le_sub_place_add_one cl X A P
    have blm_100 := finrank_le_sub_place_add_one cl X B P
    have c1 := finrank_divisor_space_mono cl (divisor_sub_point_le (A + B) P)
    by_cases a3 : finrank k (galois_double_theta_translate k (A - Finsupp.single P 1)) < finrank k (galois_double_theta_translate k A)
    · by_cases def_100 : finrank k (galois_double_theta_translate k (B - Finsupp.single P 1)) < finrank k (galois_double_theta_translate k B)
      · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (exists_section_exact_order cl).mp a3
        obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := (exists_section_exact_order cl).mp def_100
        have c2 := (exists_section_exact_order cl (A := A + B) (P := P)).mpr ⟨s * t, mul_mem_of_add_weights cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.intermediate_field_polynomial_condition_holds_6 k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem exists_unit_scalar_local_factorization {A : CartierDivisor k F} (h : 0 ≤ A) : 0 < finrank k (galois_double_theta_translate k A) :=
  (section_space_ne_bot_iff_finrank_pos cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, theta_translate_mono cl.algebraic_extension_condition_1 h (constant_mem_zero_divisor_space cl.algebraic_extension_condition_1 cl.field_algebra_condition 1), by simp⟩)

theorem finrank_canonical_eq_genus : finrank k (galois_double_theta_translate k X.K) = prime_matrix_condition_of_siegel_geometry k F := by
  have h1 := cl.chart_compatibility k F X X.K
  have h2 := cl.field_algebra_condition_13 k F 0 le_rfl
  have h3 := exists_unit_scalar_local_factorization cl (A := (0 : CartierDivisor k F)) le_rfl
  have h4 := cl.algebraic_extension_condition_2 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem clifford_inequality {V : Submodule k F} (hV : V ≠ ⊥) {D : CartierDivisor k F} (h : V ≤ galois_double_theta_translate k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  have := cl.field_algebra_condition_18 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := finrank_translate_le_add_one cl X ((section_space_ne_bot_iff_finrank_pos cl).mp (ne_bot_of_le_ne_bot hV h)) (exists_unit_scalar_local_factorization cl (sub_nonneg.mpr hD))
  have h2 := cl.chart_compatibility k F X D
  rw [add_sub_cancel, finrank_canonical_eq_genus cl X] at h1
  omega

theorem IndependentTriple.mul {V : Submodule k F} {D B : CartierDivisor k F} (h : IndependentTriple V D)
    (hB : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < B.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) : V * galois_double_theta_translate k B = galois_double_theta_translate k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => mul_mem_of_add_weights cl X (h.1 hs) ht)
    (ValuationIntegralityCriterion.divisor_polynomial_criterion cl (ValuationIntegralityCriterion.valuation_polynomial_condition_holds cl) k F X D B V h.1 h.2 (by rwa [CartierDivisor.total_degree_aeval_le_of_affine_1]))

theorem derivation_on_valuation_witness {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.algebraic_extension_condition_1] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.algebraic_extension_condition_3 k F P
  obtain ⟨z0, map_zeta_ratio_inv_action⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.finrank_le_sum_local_contributions (-((7 : ℤ) • X.K + 0) P) c → P.finrank_le_sum_local_contributions 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.place_order_antitone ?_ (P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hc (.inr le_rfl))
    rw [P.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 (inv_ne_zero z0), P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 z0]
    simp [map_zeta_ratio_inv_action]
  have d : ∀ c : F, P.finrank_le_sum_local_contributions 0 c → P.finrank_le_sum_local_contributions 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((ValuationIntegralityCriterion.finite_valuation_polynomial_bound_3 cl k F X P z hz).2 c hc).1 1
  have w := P.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 (P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (r a (h P)) (d _ (r a' (h' P))))
    (P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 z0] at w'
  refine P.place_order_antitone ?_ w'
  simp [map_zeta_ratio_inv_action]

theorem wronskian_span_bound (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) :
    IndependentTriple (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact derivation_on_valuation_witness cl X h h'
  have h_loc_23559 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels ((7 : ℤ) • X.K + 0) = 7 * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, cl.algebraic_extension_condition_2]
  obtain ⟨a, h, a0, a1⟩ := ((ValuationIntegralityCriterion.valuation_polynomial_condition_holds cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', exi_122, evr_100⟩ := ((ValuationIntegralityCriterion.valuation_polynomial_condition_holds cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [degree_sub_point]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at evr_100
  obtain ⟨z0, map_zeta_ratio_inv_action⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P (z := a' / a)
    (by rw [P.ord_div cl.intermediate_field_polynomial_condition_holds_6 exi_122 a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', theta_translate_mono cl.algebraic_extension_condition_1 (divisor_sub_point_le _ P) h', rfl⟩, ?_⟩
  rw [e, cl.intermediate_field_polynomial_condition_holds_6 k F P _ _ (pow_ne_zero 2 a0) z0, P.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end ApproximateInvariantBounds

theorem linear_independence_of_constants_field (cl : Bou_101) : wronskian_product_span_inclusion := by
  intro k K _ _ _ _ X hg
  have h := (ApproximateInvariantBounds.wronskian_span_bound cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, CartierDivisor.integral_relation_over_fraction_field, cl.algebraic_extension_condition_2 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (galois_double_theta_translate k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end w_arith.ValuedFieldExtensions_5.wit_100
