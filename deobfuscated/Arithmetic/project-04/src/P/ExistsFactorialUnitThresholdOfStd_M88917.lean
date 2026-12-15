import P.SquareCornerBounds_M87876

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace.AlgebraicIndependence_1
open IntermediateField E291425 Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem degree_eq_sum_of_support_subset (X : Place_1 k E →₀ ℕ) {T : Finset (Place_1 k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem exists_factorial_unit_threshold_of_std (v : Place_1 k E) (n : ℤ) : v.domain_vector_condition (v.eventually_norm_sub_fderiv_le_second_variable ^ n) n := v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k E]
theorem exists_computable_phase_bound {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : Place_1 k E → ℤ} (h : ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (a v)) (D : Place_1 k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : Place_1 k E, v.domain_vector_condition g (D v + a v) := by
  choose α hα using fun (v : Place_1 k E) i => v.exists_dual_tangent_expansion (D v) (f i * v.eventually_norm_sub_fderiv_le_second_variable ^ (-a v)) (((h i v).mul (exists_factorial_unit_threshold_of_std v _)).mono (add_neg_cancel _).ge)
  have padic_value_prime_zpow : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 padic_value_prime_zpow
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.eventually_norm_sub_fderiv_le_second_variable ^ (-a v) - ∑ j, α v i j • v.eventually_norm_sub_fderiv_le_second_variable ^ (j : ℕ))) * v.eventually_norm_sub_fderiv_le_second_variable ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.valuation_gap_ne_zero, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (Place_1.domain_vector_condition.pol_100 fun i _ => (hα v i).smul _).mul (exists_factorial_unit_threshold_of_std v _)
theorem exi_106 {f : E} (pair_eq_code_of_equality : f ≠ 0) {D D' : Place_1 k E →₀ ℕ} (h : ∀ v : Place_1 k E, v.domain_vector_condition f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (finite_support_place_exponents (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := sum_place_orders_eq_zero (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.valuation_pow_degree_le_of_total_degree_le f := Finset.sum_le_sum fun v _ => (v.domain_condition_iff_valuation_le pair_eq_code_of_equality).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← degree_eq_sum_of_support_subset D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← degree_eq_sum_of_support_subset D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : Place_1 k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := exists_finset_covering_complex_roots (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (flag_rank_pos ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, symmetric_shear_conjugation, q⟩ := exists_computable_phase_bound li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := exi_106 symmetric_shear_conjugation q
  omega
theorem weight_lt_of_boundary_bound {t u : E} (h : ∀ v : Place_1 k E, v.domain_vector_condition t 0 → v.domain_vector_condition u 0) : ∃ d, IntegralLieBracketBasis k t u d := by
  refine ⟨∑ v ∈ (finite_support_place_exponents (k := k) u).toFinset, (v.valuation_pow_degree_le_of_total_degree_le u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.valuation_pow_degree_le_of_total_degree_le t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.order_condition_iff_div_uniformizer.2 (Or.inr l))
  have a : (v.valuation_pow_degree_le_of_total_degree_le u).natAbs ≤ ∑ v ∈ (finite_support_place_exponents (k := k) u).toFinset, (v.valuation_pow_degree_le_of_total_degree_le u).natAbs := by
    by_cases q : v.valuation_pow_degree_le_of_total_degree_le u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : Place_1 k E => (v.valuation_pow_degree_le_of_total_degree_le u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (finite_support_place_exponents (k := k) u).toFinset, (v.valuation_pow_degree_le_of_total_degree_le u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.valuation_pow_degree_le_of_total_degree_le t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.valuation_exponent_spec_1 u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem is_transcendence_basis_sum_elim {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (finrank_adjoin_le_card_of_galois_labels k t) → E) (d : Fin (finrank_adjoin_le_card_of_galois_labels k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, IntegralLieBracketBasis k t (ω j) (d j) := by
  have := finite_dimensional_over_transcendental ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), IntegralLieBracketBasis k t (y • u) d := fun u => by
    obtain ⟨y, frame_residual, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 frame_residual), weight_lt_of_boundary_bound fun v m => v.domain_vector_condition_of_is_integral_adjoin m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem exists_shift_norm_prod_ge (root_coordinate_linear_independence : root_coordinate_subspace.divisor_space_independent_family_bound) : root_coordinate_subspace.absolute_value_condition_56 := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (finrank_adjoin_le_card_of_galois_labels k t) → E) (d : Fin (finrank_adjoin_le_card_of_galois_labels k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, IntegralLieBracketBasis k t (ω j) (d j)) → finrank_adjoin_le_card_of_galois_labels k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - finrank_adjoin_le_card_of_galois_labels k t ∈ {g | ∀ D : Place_1 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)} := fun t ht ω d li l => by
    have r := root_coordinate_linear_independence k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - finrank_adjoin_le_card_of_galois_labels k t) = D.degree + finrank_adjoin_le_card_of_galois_labels k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
  obtain ⟨h_loc_16306, d₀, a₀, b₀⟩ := is_transcendence_basis_sum_elim h₀
  have one : ∀ D : Place_1 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - prime_matrix_condition_of_siegel_geometry k E) → E, LinearIndependent k f ∧ ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ h_loc_16306 d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (exists_computable_phase_bound a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (prime_matrix_condition_of_siegel_geometry k E + 1))
    have c : ∀ i, ∀ w : Place_1 k E, w ≠ v → w.domain_vector_condition (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.domain_vector_condition (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.domain_vector_condition (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨pair_eq_code_of_equality, q⟩ := not_or.1 (v.order_condition_iff_div_uniformizer.not.1 q)
    have s := pole_degree_formula (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.domain_condition_iff_valuation_le pair_eq_code_of_equality).1 (c i w m)))] at s
    have u := (v.domain_condition_iff_valuation_le pair_eq_code_of_equality).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : prime_matrix_condition_of_siegel_geometry k E ≤ _ := Nat.sInf_le b
    omega
end root_coordinate_subspace.AlgebraicIndependence_1
