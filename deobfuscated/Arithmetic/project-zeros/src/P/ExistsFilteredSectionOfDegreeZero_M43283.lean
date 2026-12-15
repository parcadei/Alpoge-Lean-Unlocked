module
public import P.PairCoordinateInjective_M82874
public import P.ScaledInterlacedFamilyBound_M47271
public import P.EquivariantResidueFamilyEstimate_M14253
public import P.UnitDetResidueTransform_M51909
public import P.MapFinsetSum_M10057
public import P.SumBiUnionLe_M33863
public import P.PrimeWeightEstimateOfInjective_M86313
public import P.PrimeIdealExtensionStep_M48617
public import P.UniformizationPairOfNe_M38963

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMass_7

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility com_125.Cone ExtendedRiemannHypothesis_1.BlockNormalForm

def prime_power_place_element (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : endpoint_order_condition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  projective_residue_weight (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def projective_residue_element (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : endpoint_order_condition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (x : OnePoint (prime_field_alg_closure P)) :
    (w.A.res P).M.F :=
  (w.core P).exi_102 (prime_power_place_element w P h7 n e st σ' E (Function.invFun (exists_intermediate_field_with_indep_generators (P : ℕ)) x))

theorem univ_eq_pair_of_unit_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem interlaced_family_measure_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (h : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (v : ℤ) :
    projective_residue_weight S n a c E₁ E₂ (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p v) =
      sum_filtration_increments S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ := by
  rw [filtration_increments_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem endpoint_nonnegative_family_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} (hW : pri_102) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, nonnegative_function_family_bound n (st α)) (mat_106 : scale_family_condition e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (h_loc_1358 : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_loc_18522 : (σ' : ℝ) ≤ lo) (h_loc_7430 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (((k : ℝ≥0) * σ')⁻¹ • real_place_factor p (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast p ν) (fun v => projective_residue_weight S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p s)) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => b) E) (witt_lift_matrix_condition W V) := by
  classical
  obtain ⟨huniv, eva_108⟩ := univ_eq_pair_of_unit_decomposition e
  set a := st (e.up ()) with h_arg_1638
  set c := st (e.lo ()) with h_arg_3144
  set E₁ : characteristic_locus → ZMod (p ^ n) := fun ω => E ω (e.up ()) with h_loc_9427
  set E₂ : characteristic_locus → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with h_loc_11752
  set N := Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast p ν with hN
  have h_loc_17808 : siegel_uniformization_1 (exi_114 E₁ E₂) := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_pair_of_ne (E := fun α ω => E ω α) hE eva_108
  have h_loc_15795 : N.card = k := Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.card_one_point_triple h_loc_1358
  have prime_measure_eq_4 : 3 ≤ N.card := h_loc_15795 ▸ hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_le_6533 : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : nonnegative_function_family_bound n a := hst _
  have hc : nonnegative_function_family_bound n c := hst _
  have hac : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(mat_106 () i μ).1, (mat_106 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := mat_106 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have harnack_imaginary_part : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [h_loc_15795]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ matrix_comparison_of_local_data]
        nlinarith
      · nlinarith
  have int_109 : Indep (exi_114 E₁ E₂) (fun _ : characteristic_locus => ()) := ResidueSums.indep_const_of_loc h_loc_17808.1
  have hy : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => ProjectiveKobayashiChain.bounded_parameter_set_at_zero _
  have hs := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.scaled_interlaced_family_bound S hW ha hc hac σ' prime_measure_eq_4 hd h_loc_17808 int_109 hy (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p s)
  simp only [MetricCone.box_zero_eq_top, ContinuousMeasureTheory_1.finite_point_modification_zero_1] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [h_loc_15795]]
  have h_le_331 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_ne_zero_89 : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have aev_102 : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h_le_331, one_mul]
  rw [aev_102]
  set sh := combined_scale_bound N.card (σ' • a) (σ' • c) with h_loc_20222
  have h_le_8098 : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨h_loc_22028, hC'', h_loc_23450⟩ := integral_comparison_of_local_alternatives (N := N) hW (PrimeMeasure_15.family_bound_smul_of_le ha σ') (PrimeMeasure_15.family_bound_smul_of_le hc σ')
    h_le_8098 prime_measure_eq_4 hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => com_125.mat_100 p ((σ' • a) m - sh m) with h_arg_6250
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => com_125.mat_100 p ((σ' • c) m + sh m) with h_arg_1968
  have coefficient_norm_4 : projective_residue_weight S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p s) =
      projective_residue_weight S n A'' C'' E₁ E₂ (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p s) :=
    FixedPairDecomposition.projective_residue_weight_congr_1 S (fun i μ hμ => by simp [h_arg_6250, com_125.mat_100, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [h_arg_1968, com_125.mat_100, Set.indicator_of_mem hμ]) _
  have hX : siegel_uniformization_1 (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (PrimeResidueMeasures.uniformization_shear_1 h_loc_17808 (s : ZMod (p ^ n))).exists_level_three_translate
  rw [coefficient_norm_4, interlaced_family_measure_bound S h_loc_22028 hC'' (fun m μ hμ => (h_loc_23450 m μ hμ).2) h_loc_17808 s, MetricCone.smul_metric_cone_box,
    ← sum_filtration_increments_smul S h_loc_22028 _ hX, ← sum_filtration_increments_smul S hC'' _ h_loc_17808.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with h_loc_13971
  have h_cont_63 : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair eva_108, eva_108, eva_108.symm,
      Matrix.one_apply]
  have h_loc_6740 : homogeneous_mem_span_of_degree_gt S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      sum_filtration_increments S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n (σ'⁻¹ • C'') E₂ := by
    rw [homogeneous_mem_span_of_degree_gt, huniv, PrimeIndexedMeasures.sum_pair_eq_binary_sum eva_108]
    congr 1
    · simp only [h_loc_13971, ite_true]
      congr 1
      funext ω
      exact (h_cont_63 ω).1
    · simp only [h_loc_13971, eva_108.symm, ite_false]
      congr 1
      funext ω
      exact (h_cont_63 ω).2
  have h_loc_16054 : ∀ α, nonnegative_function_family_bound n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [h_loc_13971, h, ite_true]; exact PrimeMeasure_15.family_bound_smul_of_le h_loc_22028 _
    · simp only [h_loc_13971, h, ite_false]; exact PrimeMeasure_15.family_bound_smul_of_le hC'' _
  have h_loc_11894 : ∀ (f : ℝ → ℝ≥0) μ, com_125.mat_100 p f μ ≤ f μ := fun f μ => by
    unfold com_125.mat_100
    exact Set.indicator_le_self _ _ μ
  have h_lt_439 : 0 < σ' := pos_iff_ne_zero.2 h_ne_zero_89
  have h_loc_15971 : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have height_linear_forms_le : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ h_lt_439]
      refine (h_loc_11894 _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [h_loc_13971, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact height_linear_forms_le.trans (hle _ m μ)
    · simp only [h_loc_13971, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
      · exact le_trans (mul_le_mul_of_nonneg_left (h_loc_23450 m μ hμ).1 (by positivity)) height_linear_forms_le
      · simp [h_arg_1968, com_125.mat_100, Set.indicator_of_notMem hμ]
  have dif_105 : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ eva_108]
    simp
  rw [← h_loc_6740]
  exact ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.unit_det_residue_transform S h_loc_16054 hb h_loc_15971 g dif_105 hE hV

theorem uniform_coordinate_pair {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) {α γ : σ} (hαγ : α ≠ γ) :
    siegel_uniformization_1 (exi_114 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem nonnegative_family_bound_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem siegel_uniformization_fst_3 {p n : ℕ} [Fact p.Prime] {A B : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 A :=
  h.comp (prime_condition_of_surjective (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem siegel_uniformization_snd {p n : ℕ} [Fact p.Prime] {A B : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 B :=
  h.comp (prime_condition_of_surjective (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem up_ne_lo {σ : Type} (e : endpoint_order_condition Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem interlaced_family_comparison_2 {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (h : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : ℤ) :
    projective_residue_weight S n a c E₁ E₂ (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step p v) =
      sum_filtration_increments S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ := by
  rw [filtration_increments_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem exists_filtered_section_of_degree_zero (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, nonnegative_function_family_bound n (st α))
    (mat_106 : scale_family_condition e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    (∀ v, projective_residue_element w P h7 n e st σ' E (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      σ' • (w.con_100 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.con_100 P n (st (e.lo ())) (E (e.lo ())))) ∧
    finite_point_modification (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (projective_residue_element w P h7 n e st σ' E)
        (((s : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      (w.core P).exi_102 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν) (prime_power_place_element w P h7 n e st σ' E) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s)) := by
  have h_loc_16582 : siegel_uniformization_1 (exi_114 (E (e.up ())) (E (e.lo ()))) := uniform_coordinate_pair hE (up_ne_lo e)
  have hsa : nonnegative_function_family_bound n (σ' • st (e.up ())) := nonnegative_family_bound_smul (hst _) σ'
  have aev_102 : nonnegative_function_family_bound n (σ' • st (e.lo ())) := nonnegative_family_bound_smul (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mat_106 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = exists_intermediate_field_with_indep_generators (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P (ν v)) :=
      (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.exists_fixed_frame_representative_2 (ν v)).symm
    simp only [projective_residue_element]
    rw [hr, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (P : ℕ)).injective]
    simp only [prime_power_place_element]
    rw [interlaced_family_comparison_2 (w.sys P h7) hsa aev_102 hint h_loc_16582 (ν v)]
    have hu1 : siegel_uniformization_1 (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      siegel_uniformization_fst_3 (Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures.uniformization_shear_1 h_loc_16582 _)
    have hu2 : siegel_uniformization_1 (E (e.lo ())) := siegel_uniformization_snd h_loc_16582
    rw [sum_filtration_increments_smul (w.sys P h7) (hst _) σ' hu1, sum_filtration_increments_smul (w.sys P h7) (hst _) σ' hu2, ← MetricCone.smul_metric_cone_box,
      Core.map_nnreal_smul, Core.map_pair_add]
    simp only [FlatUltrafilterModel.con_100, h7, dite_true]
  · simp only [Ari_102.PrimeLocalAnalysis.real_place_factor, Core.exi_102]
    rw [← measure_hom_of_singleton_bounds]
    congr 1
    rw [Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem finite_ball_log_height_estimate (c : ℕ) (hc : 1 ≤ c) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (hR : FiniteMeasureScaleBounds c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (h_mem_1543 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (h_le_6254 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (h_arg_2908 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : FiniteIndexData.lattice_point_condition ν (s, 1)) (h_le_8393 : (|s| : ℝ) ≤ H) :
    sc.ω.hol_101 (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, h_loc_22088, h_le_6179, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_mem_2083 : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) h_le_6179)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.exists_computable_growth_exponent P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have h_loc_8922 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_19041 : (k : ℝ) ≤ sc.T := h_mem_1543.trans h_loc_8922
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, wed_100⟩
    exact hs.2 v (by rw [wed_100]; ring)
  have h_loc_1383 : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v wed_100
    rw [hN, Finset.mem_image] at wed_100
    obtain ⟨u, _, rfl⟩ := wed_100
    exact_mod_cast h_arg_2908 u
  have hM := inj_on_outside_small_exception sc.ω hH h_loc_1383 hsN (by exact_mod_cast h_le_8393)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_le_6851 : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.cubic_splitting_bound
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_le_3902 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have exh_100 : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hle_124 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ h_le_3902]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 exh_100 hle_124 (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v intermediate_field_valuation_condition_holds_3 => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) intermediate_field_valuation_condition_holds_3
    exact hs.2 v (by rw [this]; ring)


end ExtendedRiemannHypothesis_1.PrimeMass_7
