import P.ClosedProjectiveEmbedding_M93602
import P.ExistsBoundedAnnihilatorOfAeval_M43443
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1.ValuedLinearCoordinates
open AlgebraicCoordinates_1 MvPolynomial Module ValuedFieldExtensions_6 ValuedPolynomial_5.ContainsSpecialLinear_1
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem finset_sum_smul_derivation_apply {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem exists_compatible_dual_derivations (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : exists_section_derivative_matrix D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ Pai_100 D' ∧
      ∀ u', exists_section_derivative_matrix D u' = exists_section_derivative_matrix D u * exists_section_derivative_matrix D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have dif_105 : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have h_le_1633 : Q * M = 1 := Matrix.nonsing_inv_mul M dif_105
  have h_loc_2104 : M * Q = 1 := Matrix.mul_nonsing_inv M dif_105
  have h_loc_16134 : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [finset_sum_smul_derivation_apply]
    have := congrFun (congrFun h_le_1633 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, h_loc_16134, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with h_loc_18443
    have h_loc_22855 : ∀ b', E (u b') = 0 := by
      intro b'
      rw [h_loc_18443, Derivation.commutator_apply, h_loc_16134 a b', h_loc_16134 b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (compatible_derivations_and_expansion hy hD).2 E (u b')]
      exact h_loc_22855 b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, h_loc_2104, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have h_le_943 : E g = 0 := by
      rw [(compatible_derivations_and_expansion hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [h_loc_18443, Derivation.commutator_apply, sub_eq_zero] at h_le_943
    exact h_le_943
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, finset_sum_smul_derivation_apply, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, h_loc_2104, Matrix.det_one, one_mul]

theorem derivative_matrix_chart_change (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    exists_section_derivative_matrix D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : exists_section_derivative_matrix D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold exists_section_derivative_matrix
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have exc_101 : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : exists_section_derivative_matrix D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold exists_section_derivative_matrix
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have stable_subspace_of_commuting_span : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have eva_108 : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg eva_108, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [stable_subspace_of_commuting_span, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ exc_101)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem iterated_derivation_constant (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    aev_100 D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [deriv_eq_of_eq_on_generators_cons]
    by_cases h : l = []
    · subst h
      rw [iterated_derivation_nil_1]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem length_multiset_eq_degree (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem prod_pow_eq_pow_degree (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem witt_lift_exp_compatibility {D' : Fin ν → Derivation κ K K} (h : Pai_100 D') (ρ : K) : ∃ T : K →+* ClosedProjectiveEmbedding ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * aev_100 D' l g) ≤ 1) → has_normalized_inverse_data O N (T g) 1 := by
  obtain ⟨adjoint_relation_of_local_coordinates, adj_101⟩ := constant_coeff_of_separable (k := κ) h
  have := char_zero_of_field_extension κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (adjoint_relation_of_local_coordinates g) =
      aev_100 D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (cast_multi_factorial_ne_zero κ K α), mul_comm, adj_101]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp adjoint_relation_of_local_coordinates, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [iterated_derivation_nil_1]
    · simp only [hα, ↓reduceIte]
      rw [iterated_derivation_constant D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [iterated_derivation_nil_1]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [deriv_eq_of_eq_on_generators_cons, iterated_derivation_nil_1]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, prod_pow_eq_pow_degree, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [length_multiset_eq_degree]; exact hα)
    rw [length_multiset_eq_degree] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem log_deriv_det_eq_scaled_det (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    eval_coordinate_pair D₁ u = (∏ i, (u i)⁻¹) * exists_section_derivative_matrix D₁ u := by
  rw [eval_coordinate_pair, exists_section_derivative_matrix, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem nonzero_factors_of_coordinate_pair (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : eval_coordinate_pair D₁ u ≠ 0) :
    exists_section_derivative_matrix D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [log_deriv_det_eq_scaled_det] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem valuation_coordinate_pair_eq (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (eval_coordinate_pair D₁ u) = O.valuation (exists_section_derivative_matrix D₁ u) := by
  rw [log_deriv_det_eq_scaled_det, map_mul, map_prod]
  simp [map_inv₀, h]
theorem finite_scale_measure_estimate (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have wed_100 : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ wed_100)]
theorem linear_coeff_of_derivation (T : K →+* ClosedProjectiveEmbedding ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (exists_theta_relation_polynomials fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * exists_section_derivative_matrix D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have height_bihomogeneous_le : (exists_theta_relation_polynomials fun a => T (r a)) c 0 = 1 := by simp [exists_theta_relation_polynomials, h0, hr]
    have hsub : (exists_theta_relation_polynomials fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [exists_theta_relation_polynomials, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [height_bihomogeneous_le, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, exists_section_derivative_matrix]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [exists_theta_relation_polynomials, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem theta_relation_chart_change (T : K →+* ClosedProjectiveEmbedding ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (exists_theta_relation_polynomials fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * exists_section_derivative_matrix D₁ (fun b => x (c.succAbove b) / x c) :=
  linear_coeff_of_derivation T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem one_le_pow_mul_pow (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem exists_finite_derivation_family (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, eval_coordinate_pair D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* ClosedProjectiveEmbedding ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, has_normalized_inverse_data O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → has_normalized_inverse_data O N (T g) 1) ∧
        1 ≤ O.valuation (exists_theta_relation_polynomials fun a => T (x a / x c)).det ^ j * O.valuation (eval_coordinate_pair D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), exists_section_derivative_matrix D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => derivative_matrix_chart_change hD c
  have h_loc_761 : ∀ c : Fin (ν + 1), exists_section_derivative_matrix D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose BoundedTranscendenceData h_loc_23297 h_le_6358 h_le_1612 using
    (fun u hu => exists_compatible_dual_derivations hy hD hu : ∀ u : Fin ν → K, exists_section_derivative_matrix D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ Pai_100 D' ∧ ∀ u', exists_section_derivative_matrix D u' = exists_section_derivative_matrix D u * exists_section_derivative_matrix D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have h_finite_75 : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have h_loc_13776 : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have h_mem_786 : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have h_mem_1797 : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose IsBoundedIndependentPresentation h_arg_12552 h_arg_1900 using fun (u : Fin ν → K) (hu : exists_section_derivative_matrix D u ≠ 0) =>
    finite_subfield_approximation (BoundedTranscendenceData u hu) u (h_loc_23297 u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' h_finite_75
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨valuation_bound_of_not_integral, h_arg_3818⟩ : ∃ valuation_bound_of_not_integral : (Fin ν → K) → Finset (Fin ν → K),
      valuation_bound_of_not_integral = fun u => if hu : exists_section_derivative_matrix D u ≠ 0 then IsBoundedIndependentPresentation u hu else ∅ := ⟨_, rfl⟩
  have h_exists_101 : ∀ u u', u' ∈ valuation_bound_of_not_integral u → ∃ hu : exists_section_derivative_matrix D u ≠ 0, u' ∈ IsBoundedIndependentPresentation u hu := fun u u' h => by
    by_cases hu : exists_section_derivative_matrix D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : valuation_bound_of_not_integral u = IsBoundedIndependentPresentation u hu := by rw [h_arg_3818]; exact dif_pos hu
      rwa [e] at h
    · have e : valuation_bound_of_not_integral u = ∅ := by rw [h_arg_3818]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, h_le_3444, h_arg_10565⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion valuation_bound_of_not_integral :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion valuation_bound_of_not_integral) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, exists_section_derivative_matrix D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [h_le_3444, Finset.mem_singleton] at hu
      subst hu
      exact ⟨h_loc_761 c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [h_arg_10565, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := h_exists_101 u u' h'
      obtain ⟨h1, h2⟩ := nonzero_factors_of_coordinate_pair _ _ (h_arg_12552 u hu0 u' h'').1
      exact ⟨by rw [h_le_1612 u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [log_deriv_det_eq_scaled_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have exists_square_parameter_configuration : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, exists_section_derivative_matrix D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : exists_section_derivative_matrix D u ≠ 0,
      u' ∈ valuation_bound_of_not_integral u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (eval_coordinate_pair (BoundedTranscendenceData u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (aev_100 (BoundedTranscendenceData u hu) l g) ≤ O.valuation (eval_coordinate_pair (BoundedTranscendenceData u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : exists_section_derivative_matrix D u ≠ 0
    · by_cases h_loc_12522 : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := h_arg_1900 u hu O h_loc_12522 1 h_loc_13776 one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg h_mem_2452 => (h3 l hl).1 g hg h_mem_2452⟩⟩
        · have e : valuation_bound_of_not_integral u = IsBoundedIndependentPresentation u hu := by rw [h_arg_3818]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h h_loc_12522⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using exists_square_parameter_configuration
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, h_le_3444]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [h_arg_10565, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : exists_section_derivative_matrix D (p i) ≠ 0, p (i + 1) ∈ valuation_bound_of_not_integral (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (aev_100 (BoundedTranscendenceData (p i) hu) l g) ≤ O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 has_deriv_at_radial_eval using hG
  obtain ⟨is_analytic_over, h_loc_16840⟩ : ∃ is_analytic_over : ℕ → O.ValueGroup, ∀ i, is_analytic_over i = O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, blo_104⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (exists_section_derivative_matrix D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have h_loc_16021 : J 0 = 1 := by rw [blo_104, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have h_loc_8545 : ∀ i, J (i + 1) = J i * is_analytic_over i := fun i => by
    rw [blo_104, blo_104, h_loc_16840, h_le_1612 (p i) (hu i) (p (i + 1)), map_mul, ← valuation_coordinate_pair_eq O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have h_le_6186 : ∀ i, 1 ≤ is_analytic_over i := fun i => by rw [h_loc_16840]; exact hR1 i
  have h_loc_10973 : ∀ m, J m = ∏ i ∈ Finset.range m, is_analytic_over i := by
    intro m
    induction m with
    | zero => rw [h_loc_16021, Finset.prod_range_zero]
    | succ m ih => rw [h_loc_8545, ih, Finset.prod_range_succ]
  have h_mono_15 : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [h_loc_8545]
    exact le_mul_of_one_le_right' (h_le_6186 i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, mul_vec_mem_kernel, stable_subspace_of_commuting_span⟩ := (Finset.range (j' + 1)).exists_min_image is_analytic_over ⟨0, by simp⟩
  have ten_101 : is_analytic_over i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [h_loc_10973]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) is_analytic_over (is_analytic_over i0) stable_subspace_of_commuting_span
    rwa [Finset.card_range] at h
  have h_le_7274 : J i0 ≤ J (j' + 1) := h_mono_15 (Finset.mem_range.1 mul_vec_mem_kernel).le
  have h_ne_zero_1113 : eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := h_exists_101 _ _ (hnx i0)
    exact (h_arg_12552 (p i0) hu' _ h').1
  obtain ⟨T, h_lt_1099, adj_101, pol_110, h_loc_17789⟩ := witt_lift_exp_compatibility (h_le_6358 (p i0) (hu i0)) ((eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have noe_100 : ∀ g ∈ S', g ∈ O → has_normalized_inverse_data O N (T g) 1 := fun g hg h_mem_2452 =>
    h_loc_17789 O N g hO fun l hl => finite_scale_measure_estimate O _ _ _ h_ne_zero_1113 (has_deriv_at_radial_eval i0 l hl g hg h_mem_2452)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, h_lt_1099, adj_101,
    fun a => noe_100 _ (h_mem_786 a c) (hc a), fun g hg h_mem_2452 => noe_100 g (h_mem_1797 g hg) h_mem_2452, ?_⟩
  have hlast : O.valuation (eval_coordinate_pair D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [blo_104, map_mul, valuation_coordinate_pair_eq O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine one_le_pow_mul_pow O _ (is_analytic_over i0) (J i0) _ _ ?_ ten_101 h_le_7274
  rw [theta_relation_chart_change T _ _ adj_101 pol_110 x c (hx0 c), blo_104, h_loc_16840]
  have hch := hjc c
  rw [h_le_1612 (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have wed_100 := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at wed_100
  have hr0 : O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_1113
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (exists_section_derivative_matrix (BoundedTranscendenceData (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (exists_section_derivative_matrix D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (eval_coordinate_pair (BoundedTranscendenceData (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (exists_section_derivative_matrix D (p i0)) * O.valuation (exists_section_derivative_matrix (BoundedTranscendenceData (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [wed_100, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end ValuedPolynomial_5.ContainsSpecialLinear_1.ValuedLinearCoordinates
