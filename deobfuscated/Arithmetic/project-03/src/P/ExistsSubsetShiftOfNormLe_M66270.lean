import P.HouseZero_M69078

noncomputable section
namespace w_arith.D.integral_house_bound
open NumberField Polynomial w_arith.D.CharacteristicPhaseAction w_arith.D.CommonModulusApproximation_1

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem card_infinite_places_le : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem card_small_translates_le_one (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have evr_100 : j₁ < j₂ + 1 := by exact_mod_cast a1
  have blm_100 : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem exists_subset_shift_of_norm_le (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_small_translates_le_one w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact card_infinite_places_le
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, h_mem_2158, h_le_4432⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at h_le_4432
  refine ⟨j, by rw [hS, Finset.mem_range] at h_mem_2158; omega, fun h0 => h_le_4432.2 (Finset.mem_filter.2 ⟨h_mem_2158, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact h_le_4432.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_mem_2158, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem WeightedMonicPolynomial.singular_etale_chart_of_integral_map {a N : ℕ} {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition) :
    CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial rational_matrix_algebra_extension_condition) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem log_house_bound_of_integral_extension {cr : ℕ → ℕ → ℕ → ℕ} (hs : ternary_growth_condition cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition) {L : ℝ} (hL : 0 ≤ L)
    (h_loc_23519 : ∀ i e, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hei_103 : MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement_1.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap (𝓞 F) F) (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
      exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) := by
    rw [derivative_map]
    exact map_norm_adjoin_root_1 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative rational_matrix_algebra_extension_condition)
  have h_loc_577 := resultant_derivative_homogeneous (WeightedMonicPolynomial.singular_etale_chart_of_integral_map hG)
  have hh : (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).IsHomogeneous (N * (a * (N - 1))) :=
    homogeneous_of_map_homogeneous hinj (by rw [is_unit_of_matrix_base_change]; exact h_loc_577)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) with h_loc_20177
  have h_loc_11712 : Polynomial.aeval t P = 0 := by rw [h_loc_20177, aeval_bivariate_specialization, is_unit_of_matrix_base_change]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply hei_103
    rw [eval_zero_one_eq_coeff h_loc_577, ← is_unit_of_matrix_base_change, MvPolynomial.coeff_map, ← coeff_aeval_one_x_1 hh, ← h_loc_20177,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_loc_11712)
  rw [Algebra.smul_def] at hy
  have h1 := height_bound_of_integral_multiple hc0 hy hw
  have hlc : w_arith.translated_modular_norm.lie_hom_of_commutator P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases homogeneous_specialization_coeff hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have log_height_le_of_size_bound := hs a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (derivative_coeff_homogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h_loc_23519 hDL e
      have lie_bracket_eq_zero_of_ne : P.coeff P.natDegree = (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).coeff e := he
      unfold w_arith.translated_modular_norm.lie_hom_of_commutator
      rw [leadingCoeff, lie_bracket_eq_zero_of_ne]
      exact log_height_le_of_size_bound
  linarith

end Root

end w_arith.D.integral_house_bound

namespace w_arith.D
open NumberField Polynomial w_arith.D.CharacteristicPhaseAction w_arith.D.CommonModulusApproximation_1 w_arith.D.integral_house_bound

section ScaleStepHypotheses
variable {F : Type} [Field F] [NumberField F]
open Module

def integer_height_bound (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def integral_ring_bound (a N d : ℕ) : ℕ := (a * N + 2) * (integer_height_bound a N d + d + 2)

def derived_degree_bound (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + integral_ring_bound a N d) + 1 + integer_height_bound a N d + integral_ring_bound a N d

theorem integral_ring_linear_bound {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ integer_height_bound a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ integral_ring_bound a N d * X := by
  have key : n + (1 + n + c) * d + n * integer_height_bound a N d ≤ integral_ring_bound a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (integer_height_bound a N d) hn
    unfold integral_ring_bound
    nlinarith
  have commutator_of_weight_vector : ((n + (1 + n + c) * d + n * integer_height_bound a N d : ℕ) : ℝ) ≤ integral_ring_bound a N d := by
    exact_mod_cast key
  push_cast at commutator_of_weight_vector
  have hj' : (j : ℝ) ≤ integer_height_bound a N d := by exact_mod_cast hj
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right form_nonneg_of_mem hX
  have e2 : (n : ℝ) * j ≤ n * integer_height_bound a N d * X :=
    (mul_le_mul_of_nonneg_left hj' form_nonneg_of_mem).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * integer_height_bound a N d) * X := by nlinarith
    _ ≤ integral_ring_bound a N d * X := mul_le_mul_of_nonneg_right commutator_of_weight_vector (by linarith)

theorem abc_height_zero_1 : AbcStatement_1.ht (0 : F) = 0 := by
  simp [AbcStatement_1.ht]

theorem log_max_house_eq_zero {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem house_nat_cast_1 (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem derived_degree_condition {cr : ℕ → ℕ → ℕ → ℕ} (hs : ternary_growth_condition cr) : multiplicity_bound_condition (derived_degree_bound cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set h_loc_23597 := specialization_height G α β lam with h_loc_21112
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have h_le_522 : ∀ p : OrthogonalTripotentDecomposition F, 0 ≤ hP_1 p := fun p => Finset.sum_nonneg fun _ _ => abc_height_nonnegative _
  have h_le_2722 : 0 ≤ bivariate_coefficient_height G := Finset.sum_nonneg fun _ _ => h_le_522 _
  have h_le_7408 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := abc_height_nonnegative α
  have h_ne_zero_1056 := abc_height_nonnegative β
  have h_le_6593 := h_le_522 lam
  have hX1 : 1 ≤ h_loc_23597 := by simp only [h_loc_21112, specialization_height]; linarith
  have h_loc_24386 : 0 ≤ h_loc_23597 := by linarith
  have hsum : bivariate_coefficient_height G + hP_1 lam + AbcStatement_1.ht α + AbcStatement_1.ht β ≤ h_loc_23597 := by simp only [h_loc_21112, specialization_height]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := integer_height_bound a N d with h_loc_2352
  set K0 := integral_ring_bound a N d with h_arg_14166
  have commute_adjoin_of_commute_pow : ((derived_degree_bound cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [derived_degree_bound, h_loc_2352, h_arg_14166]
    push_cast
    ring
  have h_loc_9209 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have h_le_5150 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_loc_16021 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_loc_7158 : (0 : ℝ) ≤ (derived_degree_bound cr a N d : ℝ) * h_loc_23597 := by positivity
  have h_loc_15628 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg h_loc_9209 (by positivity)
  have h_loc_4339 : (K0 : ℝ) * h_loc_23597 ≤ (derived_degree_bound cr a N d : ℝ) * h_loc_23597 := by
    refine mul_le_mul_of_nonneg_right ?_ h_loc_24386
    rw [commute_adjoin_of_commute_pow]
    linarith only [h_loc_15628, h_loc_16021]
  have h_loc_5767 : (J : ℝ) * h_loc_23597 ≤ (derived_degree_bound cr a N d : ℝ) * h_loc_23597 := by
    refine mul_le_mul_of_nonneg_right ?_ h_loc_24386
    rw [commute_adjoin_of_commute_pow]
    linarith only [h_loc_15628, h_le_5150]
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_lt_780 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : OrthogonalTripotentDecomposition F).coeff e = 0 := fun e => by simp
  have h_loc_12309 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases exc_101 : t = 0
  · left
    rw [exc_101, abc_height_zero_1]
    exact h_loc_7158
  have h_loc_15054 := resultant_derivative_homogeneous hD.form
  have h_ne_zero_829 := derivative_resultant_ne_zero_of_irreducible hD
  obtain ⟨j, h_le_535, h_ne_zero_254, h_loc_4901⟩ := exists_subset_shift_of_norm_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (exists_residue_specialization G (derivative G))) (dehomogenize_ne_zero_of_homogeneous_1 h_loc_15054 h_ne_zero_829)
  have h_mem_362 : j ≤ J := h_le_535.trans (by
    rw [hd, h_loc_2352, integer_height_bound]
    exact Nat.add_le_add_left (nat_degree_dehomogenize_le_of_homogeneous h_loc_15054) _)
  have h_loc_20886 : MvPolynomial.eval ![-(j : F), 1] (exists_residue_specialization G (derivative G)) ≠ 0 := by
    rwa [eval_dehomogenize_1] at h_ne_zero_254
  have h_lt_840 : (j : ℝ) ≤ J := by exact_mod_cast h_mem_362
  have h_loc_6383 : (j : ℝ) * Real.log 2 ≤ J * h_loc_23597 :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul h_lt_840 h_loc_5194 h_lt_780 h_loc_16021
      _ ≤ J * h_loc_23597 := mul_le_mul_of_nonneg_left hX1 h_loc_16021
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_loc_4901 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_loc_6798 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ exc_101]; ring
    rw [e]
    exact mul_ne_zero exc_101 hu0
  have h_loc_7005 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff exc_101, add_mul, inv_mul_cancel₀ exc_101],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_loc_4901 w
    rw [h_loc_7005, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_loc_2629 := (w_arith.F.uniform_box_bounds_1 F (t⁻¹ + (j : F))).2.2.1
  have h_loc_12409 := (w_arith.F.uniform_box_bounds_1 F t).2.2.1
  have h_loc_11172 : AbcStatement_1.ht (t / (1 + (j : F) * t)) ≤ AbcStatement_1.ht t + j * Real.log 2 := by
    rw [h_loc_7005, h_loc_2629]
    have := height_add_natural_le t⁻¹ j
    rwa [h_loc_12409] at this
  have h_le_6142 : AbcStatement_1.ht t ≤ AbcStatement_1.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_loc_7005, h_loc_2629]
    have := height_sub_nat_le_1 (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, h_loc_12409] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_denominator_height_le (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_denominator_height_le lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, h_loc_22255, h_ne_zero_942, h_arg_239⟩ := exists_common_denominator_height_le (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) h_loc_22255
  have definable_is_homogeneous : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with h_loc_18331
  have h_loc_7750 : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have h_loc_24150 : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have h_mem_879 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := h_loc_24150 m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (h_loc_7750 _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have h_loc_3376 : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := h_loc_24150 m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (h_loc_7750 _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have h_loc_9477 : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := h_loc_24150 m₃ _ (h_ne_zero_942 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (h_loc_7750 _) h
  have h_loc_20524 : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := h_loc_24150 m₃ _ (h_ne_zero_942 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (h_loc_7750 _) h
  have h_le_4430 : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * h_loc_23597 := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement_1.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * bivariate_coefficient_height G := by
      rw [Finset.sum_sigma, bivariate_coefficient_height, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP_1, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement_1.ht (lam.coeff e) = finrank ℚ F * hP_1 lam := by
      rw [hP_1, Finset.mul_sum]
    have spe_100 : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement_1.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement_1.ht α + AbcStatement_1.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [spe_100, hdR] at h_arg_239
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum has_matrix_derivative_at_ratio
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at h_arg_239
    linarith only [this, hl₁, hl₂, h_arg_239]
  have h_loc_18716 : ∀ x : F, AbcStatement_1.ht x ≤ h_loc_23597 → Real.log (max 1 (house x)) ≤ d * h_loc_23597 := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := log_house_le_finrank_mul_height x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx has_matrix_derivative_at_ratio)
  have hco_100 : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * h_loc_23597 := by
    intro i e
    refine h_loc_18716 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc AbcStatement_1.ht ((G.coeff i).coeff e) ≤ hP_1 (G.coeff i) :=
            Finset.single_le_sum (f := fun e => AbcStatement_1.ht ((G.coeff i).coeff e)) (fun _ _ => abc_height_nonnegative _) he
          _ ≤ bivariate_coefficient_height G := Finset.single_le_sum (f := fun i => hP_1 (G.coeff i)) (fun _ _ => h_le_522 _) hi
          _ ≤ h_loc_23597 := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, abc_height_zero_1]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, abc_height_zero_1]
      linarith
  have h_le_7177 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * h_loc_23597 := by
    intro e
    refine h_loc_18716 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement_1.ht (lam.coeff e) ≤ hP_1 lam :=
          Finset.single_le_sum (f := fun e => AbcStatement_1.ht (lam.coeff e)) (fun _ _ => abc_height_nonnegative _) he
        _ ≤ h_loc_23597 := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, abc_height_zero_1]
      linarith
  have h_cont_131 : Real.log (max 1 (house α)) ≤ d * h_loc_23597 := h_loc_18716 α (by linarith)
  have h_le_8613 : Real.log (max 1 (house β)) ≤ d * h_loc_23597 := h_loc_18716 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at h_mem_879 h_loc_3376 h_loc_9477 h_loc_20524 h_le_4430 hm1 definable_is_homogeneous
  have h_loc_14016 : (m : ℝ) ≤ Real.exp (d * h_loc_23597) := (Real.log_le_iff_le_exp (by positivity)).1 h_le_4430
  have h_le_6322 : ∀ i, (G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := scaled_affine_substitution_integral (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [binary_weight_eq_sum] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_loc_7750 m) (e 0 + e 1 - 1)) (h_mem_879 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨rational_matrix_algebra_extension_condition, h_ne_zero_631⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_le_6322 i))
  have h_loc_9834 : map_integral_polynomial rational_matrix_algebra_extension_condition = G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F) := h_ne_zero_631
  obtain ⟨h_arg_5326, h_le_621⟩ := RingHom.mem_range.1 (scaled_affine_substitution_integral lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_loc_7750 m) (e 0 + e 1 + 1)) (h_loc_3376 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_loc_9477 (R.mul_mem (h_loc_7750 j) h_loc_20524))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_loc_20524
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_loc_20028 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_loc_5004 : Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) := by
    rw [h_loc_9834, h_le_621, hα₁', h_loc_20028]
    exact tripotent_polynomial_substitution hD definable_is_homogeneous (j : F)
  have hne_107 : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition := weighted_monic_of_map RingOfIntegers.coe_injective (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 h_loc_5004.form)
  have h_loc_21985 : exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) =
      affine_substitution_1 (m : F) (j : F) (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_9834]
    exact specialization_affine_substitution hD.form.monic _ _
  have hei_103 : MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
    rw [h_loc_21985, eval_affine_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_binary_form_smul h_loc_15054]
    exact mul_ne_zero (pow_ne_zero _ definable_is_homogeneous) h_loc_20886
  have wed_100 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_loc_2830 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_21985, eval_affine_substitution, wed_100, eval_binary_form_smul h_loc_15054]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_loc_9834, eval_affine_fractional_substitution hD.form (m : F) (j : F) s t h_loc_6798, hst, mul_zero]
  have h_loc_9431 : ∀ i e, (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i).coeff e := by
    intro i e
    rw [← h_loc_9834, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_loc_1919 : ∀ i e, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * h_loc_23597 := by
    intro i e
    rw [h_loc_9431, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_house_affine_coeff_le (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (hco_100 i)
        h_le_4430 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (integral_ring_linear_bound hn (by omega) h_mem_362 hX1)
    · have hle : house (((affine_substitution_1 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one]
          · rw [house_zero]
            exact zero_le_one
      rw [log_max_house_eq_zero hle]
      positivity
  have h_loc_13077 : ∀ e, Real.log (max 1 (house ((h_arg_5326.coeff e : 𝓞 F) : F))) ≤ K0 * h_loc_23597 := by
    intro e
    have hce : ((h_arg_5326.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * affine_substitution_1 (m : F) (j : F) lam).coeff e := by
      rw [← h_le_621, MvPolynomial.coeff_map]
    rw [hce]
    have h := log_house_affine_coeff_le hD.homogeneous_pred m j 2 hm1 (by positivity) h_le_7177 h_le_4430 e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (integral_ring_linear_bound (by omega) (by omega) h_mem_362 hX1)
  have h_loc_3861 : ∀ x : F, Real.log (max 1 (house x)) ≤ d * h_loc_23597 → house ((m : F) * x) ≤ Real.exp (2 * (d * h_loc_23597)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * h_loc_23597) * Real.exp (d * h_loc_23597) := by
          rw [house_nat_cast_1]
          exact mul_le_mul h_loc_14016 (house_le_exp_of_height_bound hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * h_loc_23597)) := by rw [← Real.exp_add]; ring_nf
  have h_loc_11426 := integral_ring_linear_bound (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_mem_362 hX1
  push_cast at h_loc_11426
  have h_loc_5756 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * h_loc_23597 := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * h_loc_23597)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * h_loc_23597)) + j * Real.exp (2 * (d * h_loc_23597)) := by
            rw [house_nat_cast_1]
            exact add_le_add (h_loc_3861 α h_cont_131) (mul_le_mul_of_nonneg_left (h_loc_3861 β h_le_8613) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * h_loc_23597)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * h_loc_23597)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * h_loc_23597)) := (Real.exp_add _ _).symm
    refine (log_max_house_le (by positivity) h).trans ?_
    linarith only [h_loc_11426]
  have h_loc_12144 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * h_loc_23597 := by
    rw [h_loc_20028]
    refine (log_max_house_le (by positivity) (h_loc_3861 β h_le_8613)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [h_loc_11426, this]
  have h_loc_12560 : (K0 : ℝ) * h_loc_23597 ≤ (N + K0) * h_loc_23597 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left lie_103) h_loc_24386
  have h_loc_20842 : ∀ i e, Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * h_loc_23597 := by
    intro i e
    rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * h_loc_23597) := by
        have e1 : ((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_nat_cast_1, Real.exp_add]
        refine mul_le_mul ?_ (house_le_exp_of_height_bound (h_loc_1919 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_max_house_le (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * h_loc_23597 := le_mul_of_one_le_right lie_103 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hne_107.deg]; omega), h_loc_12309, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) = 0 := by
      rw [h_loc_2830, hz, mul_zero]
    have scaled_root_bound := log_house_bound_of_integral_extension hs hd hne_107 (L := (N + K0) * h_loc_23597) (by positivity)
      (fun i e => (h_loc_1919 i e).trans h_loc_12560) h_loc_20842 hei_103 hz' hw'
    rw [commute_adjoin_of_commute_pow]
    have h3 := mul_le_mul_of_nonneg_left hX1 h_loc_9209
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * h_loc_23597) = cr a N d + cr a N d * N * h_loc_23597 + cr a N d * K0 * h_loc_23597 := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * h_loc_23597 =
        cr a N d * h_loc_23597 + cr a N d * N * h_loc_23597 + cr a N d * K0 * h_loc_23597 + h_loc_23597 + J * h_loc_23597 + K0 * h_loc_23597 := by ring
    have h_loc_22437 : (0 : ℝ) ≤ K0 * h_loc_23597 := mul_nonneg h_le_5150 h_loc_24386
    rw [e2]
    linarith only [h_le_6142, scaled_root_bound, h_loc_6383, h3, h_loc_5194, hX1, e1, h_loc_22437]
  · right
    refine ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), hne_107, h_loc_5004,
      fun i e => (h_loc_1919 i e).trans h_loc_4339, h_loc_5756.trans h_loc_4339, h_loc_12144.trans h_loc_4339, fun e => (h_loc_13077 e).trans h_loc_4339, hei_103,
      ?_, exists_ad_nilpotent_eigenvector_of_row_pairings, by linarith only [h_le_6142, h_loc_6383, h_loc_5767], by linarith only [h_loc_11172, h_loc_6383, h_loc_5767], hw'⟩
    rw [h_loc_2830]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero definable_is_homogeneous h_loc_6798)) hz

end ScaleStepHypotheses

end w_arith.D
