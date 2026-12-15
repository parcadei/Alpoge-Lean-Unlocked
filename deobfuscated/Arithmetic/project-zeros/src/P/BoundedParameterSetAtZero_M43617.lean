module

public import P.FinitePlaceSumPermLe_M41889
public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ScaledInterlacedFamilyBound_M47271
public import P.FamilyBoundSmul_M43210
public import P.SumFiltrationIncrementsCongr_M91076
public import P.PeriodicFamilyOfInjectiveResidues_M38030
public import P.PrimeConeSummability_M96020
public import P.MatrixSplittingShear_M71721
public import P.EventuallyNormSubFderivLeSecondVariabl_M32731
public import P.FinitePointModificationZero_M91008
public import P.ConcatenateIntervalsBound_M72443
public import P.CubicHeightEstimate_M12678

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ProjectiveResidues

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

open Classical in
theorem vanishing_on_residue_lifts {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.exi_102 (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    finite_point_modification p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.exi_102 (real_place_factor p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, exists_intermediate_field_with_indep_generators (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, exists_intermediate_field_with_indep_generators (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold real_place_factor
  show _ = Fin_101.map_mem_cone_of_maps_generators c.φ (c.eta_100 Unit) _
  rw [← measure_hom_of_singleton_bounds (p := p) (φ := c.φ) (hφ := c.eta_100 Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (exists_intermediate_field_with_indep_generators (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply finite_point_modification_congr
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (exists_intermediate_field_with_indep_generators (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem uniform_prime_power_estimate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (sum_filtration_increments S n a E) (sum_filtration_increments S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.dist_sq_filtration_sums S ha hb hE
  have h_loc_5629 : ∀ i ∈ Finset.range n, Ari_102.Pri_101.summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a i)) (com_125.mat_100 p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with has_fderiv_at_im_of_has_deriv_at
    · exact com_125.ArithmeticAverages_1.prime_cone_summability hA hAB hδ (exists_ad_nilpotent_eigenvector_of_row_pairings i) (fun μ eva_108 => (hsupp i μ eva_108).2)
    · have hab : a i = b i := by
        funext μ
        by_contra eva_108
        exact has_fderiv_at_im_of_has_deriv_at (hsupp i μ eva_108).1
      rw [hab]
      unfold Ari_102.Pri_101.summable_on_cone_of_polynomial_bound
      simp
  have hbound : Cone.subspace_comparison p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.subspace_comparison
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) h_lt_325)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (sum_filtration_increments S n a E) (sum_filtration_increments S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem nonnegative_family_bound_mono {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound m a) (hmn : m ≤ n) : nonnegative_function_family_bound n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem difference_support_and_lower_bound {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    nonnegative_function_family_bound n (a - Cone.combined_scale_bound k a c) ∧ nonnegative_function_family_bound n (c + Cone.combined_scale_bound k a c) ∧
      ∀ i μ, (c + Cone.combined_scale_bound k a c) i μ ≤ (a - Cone.combined_scale_bound k a c) i μ ∧
        (a - Cone.combined_scale_bound k a c) (i + 1) μ ≤ (c + Cone.combined_scale_bound k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.combined_scale_bound k a c i μ + Cone.combined_scale_bound k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.combined_scale_bound
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have finite_place_sum_le_height_add_error : ∀ i μ, c i μ + Cone.combined_scale_bound k a c i μ ≤ a i μ - Cone.combined_scale_bound k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.combined_scale_bound k a c m) := by
    intro m
    unfold Cone.combined_scale_bound
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨Dua_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨Dua_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨finite_place_sum_le_height_add_error i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (h_le_6021 m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (finite_place_sum_le_height_add_error m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (finite_place_sum_le_height_add_error m μ).trans (tsub_le_self.trans (h_le_6021 m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((finite_place_sum_le_height_add_error (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.combined_scale_bound k a c m μ = 0
    simp [Cone.combined_scale_bound, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem holds_outside_exception_of_large_primes (ω : indexed_polynomial_family_parameter_condition) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.hol_101 ε Q := by
  classical
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.seven_le_mem P hP))]
  simpa using hε

theorem bounded_parameter_set_at_zero {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} (Z : characteristic_locus → Γ) :
    PrimeLocalAnalysis.bou_100 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.nnreal_zero_smul]

end ExtendedRiemannHypothesis_1.ProjectiveResidues
