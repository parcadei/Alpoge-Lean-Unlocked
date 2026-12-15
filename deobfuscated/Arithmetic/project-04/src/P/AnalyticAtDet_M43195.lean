module
public import P.ModularFunctionFamily_M93401
public import P.EvenMatrixWeightRelation_M41469
public import P.EvenMatrixFunctionBound_M14179

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open Filter Topology Function
open scoped Manifold ComplexConjugate

private lemma iterate_dslope_eq_deriv_div_factorial {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (l : ℕ) :
    (swap dslope c)^[l] f c = iteratedDeriv l f c / l.factorial := by
  obtain ⟨P, r, hP⟩ := hf
  rw [← (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope l ⟨r, hP⟩).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 l, nsmul_eq_mul,
    FormalMultilinearSeries.coeff]
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  field_simp
  rfl

private lemma analytic_factor_at_zero_of_order {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ)
    (h : ∀ l < k, iteratedDeriv l f c = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c = iteratedDeriv k f c / k.factorial ∧
      ∀ z, f z = (z - c) ^ k * g z := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨(swap dslope c)^[k] f, ⟨_, hP.has_fpower_series_iterate_dslope_fslope k⟩,
    iterate_dslope_eq_deriv_div_factorial ⟨P, hP⟩ k, fun z => ?_⟩
  refine (pow_sub_smul_iterate_dslope_of_zero k (fun l hl => ?_) z).symm
  rw [iterate_dslope_eq_deriv_div_factorial ⟨P, hP⟩ l, h l hl, zero_div]

private lemma eq_of_continuous_punctured_eq {f g : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : f =ᶠ[𝓝[≠] c] g) : f c = g c :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

private lemma analytic_at_of_im_pos {f : ℍ → ℂ} (hf : MDiff f) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) c :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma eventually_im_pos {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, 0 < z.im :=
  nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma eventually_ne_zero_upper_half_plane {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.im}) {w : ℂ} (hw : 0 < w.im) (hfw : f w ≠ 0) {c : ℂ}
    (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  exact hfw (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hc (h.mono fun z hz => not_not.mp hz) hw)

private lemma eventually_ne_zero_of_mdiff {D : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, D (ofComplex z) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hD0
  exact eventually_ne_zero_upper_half_plane (fun z hz => analytic_at_of_im_pos hD hz)
    τ.im_pos (by rwa [ofComplex_apply]) hc

private lemma coe_modular_inversion (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul]

private lemma modular_inversion_twice (τ : ℍ) : ModularGroup.S • ModularGroup.S • τ = τ := by
  ext
  rw [coe_modular_inversion, coe_modular_inversion]
  simp

private lemma matrix_fourier_transform_S (hL : matrix_fourier_inversion_and_hyperplane_sum) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (h_mem_2232 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_le_6322 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ))
    {τ : ℍ} (hτ : D τ ≠ 0) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : G (-X) τ = G X τ := by
  have h1 := h_le_6322 X (ModularGroup.S • τ) ((h_mem_2232 τ).1 hτ)
  rw [modular_inversion_twice, coe_modular_inversion] at h1
  simp only [h_le_6322 _ τ hτ] at h1
  have key := (hL p).1 (fun Z => G (-Z) τ) (-X)
  simp only [neg_neg] at key
  rw [← key, h1]
  have h_le_4907 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hadj : ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod p), (-Y).adjugate = -Y.adjugate := fun Y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  have hinner : ∀ Y, ∑ Z, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing (-X) Y) * ZMod.stdAddChar (zmod_two_by_two_matrix_pairing Y Z) *
      G (-Z) τ = ∑ Z, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing Y Z) * G Z τ := by
    intro Y
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun Z => by simp [zmod_two_by_two_matrix_pairing, hadj]
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => by field_simp

private lemma continuous_simple_zero_quotient {ι : Type*} [Fintype ι] {c : ℂ} {N : ℕ} {φ ψ A : ℂ → ℂ}
    {B : ι → ι → ℂ} {Gc g : ι → ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c) (h_loc_9247 : ψ c ≠ 0)
    (hφc : ContinuousAt φ c) (hA : ContinuousAt A c) (hg : ∀ X, ContinuousAt (g X) c)
    (h_le_422 : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z)
    (h_loc_11455 : ∀ X, ∀ᶠ z in 𝓝[≠] c, Gc X (φ z) = A z * ∑ Y, B X Y * Gc Y z) (X : ι) :
    g X c = ψ c ^ N * A c * ∑ Y, B X Y * g Y c := by
  have h_loc_17771 : φ c = c := by simpa [sub_eq_zero] using hφ.self_of_nhds
  have eva_108 : ∀ᶠ z in 𝓝[≠] c, φ z ≠ c := by
    filter_upwards [nhdsWithin_le_nhds hφ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hψ.eventually_ne h_loc_9247)] with z h1 h2 h3 h
    rw [h, sub_self] at h1
    exact mul_ne_zero (sub_ne_zero.2 h2) h3 h1.symm
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [h_loc_17771] using hφc.tendsto : Tendsto φ (𝓝 c) (𝓝 c)).mono_left nhdsWithin_le_nhds)
      eva_108
  have hcomp : ∀ᶠ z in 𝓝[≠] c, (g X ∘ φ) z = ψ z ^ N * A z * ∑ Y, B X Y * g Y z := by
    filter_upwards [htend.eventually (h_le_422 X), h_loc_11455 X, nhdsWithin_le_nhds hφ,
      Filter.eventually_all.2 h_le_422] with z h1 h2 h3 h5
    rw [Function.comp_apply, h1, h3, h2, mul_pow]
    simp only [h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have := eq_of_continuous_punctured_eq ((hg X).comp_of_eq hφc h_loc_17771) (by fun_prop) hcomp
  simpa [h_loc_17771] using this

private lemma analytic_family_common_factor {ι : Type*} [Fintype ι] {c : ℂ} {N k : ℕ} (hk : k < N)
    {Gc g F : ι → ℂ → ℂ} {H : ℂ → ℂ} {v : ι → ℂ} (hg : ∀ X, AnalyticAt ℂ (g X) c)
    (h_le_422 : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z) (hF : ∀ X, AnalyticAt ℂ (F X) c)
    (hF0 : ∀ X, ∀ l < k, iteratedDeriv l (F X) c = 0) (h_irred_35 : ∀ X, iteratedDeriv k (F X) c = v X)
    (hH : AnalyticAt ℂ H c) (h_loc_7251 : ∀ᶠ z in 𝓝[≠] c, ∑ X, F X z * Gc X z = H z) :
    ∑ X, v X * g X c = 0 := by
  choose f hf hfc hFf using fun X => analytic_factor_at_zero_of_order (hF X) k (hF0 X)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : ∀ᶠ z in 𝓝[≠] c, ∑ X, f X z * g X z = (z - c) ^ (m + 1) * H z := by
    filter_upwards [h_loc_7251, self_mem_nhdsWithin, Filter.eventually_all.2 h_le_422] with z h1 h2 h3
    apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.2 h2))
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [h3 X, hFf X z]
    ring
  have hc := eq_of_continuous_punctured_eq (by fun_prop) (by fun_prop) h1
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, hfc, h_irred_35] at hc
  have matrix_comparison_of_local_data : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have : ∑ X, v X * g X c = k.factorial * ∑ X, v X / k.factorial * g X c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by field_simp
  rw [this, hc, mul_zero]

private lemma analytic_at_modular_discriminant_1 (hO : valuation_bound_condition_7) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => modular_discriminant (ofComplex z)) c := by
  have h := hO (ofComplex c)
  rw [show ((ofComplex c : ℍ) : ℂ) = c by rw [ofComplex_apply_of_im_pos hc]] at h
  have ha : AnalyticAt ℂ (fun z => modular_discriminant (ofComplex z) - modular_discriminant (ofComplex c)) c := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at h
    split_ifs at h <;> norm_num at h
  exact (ha.add (analyticAt_const (v := modular_discriminant (ofComplex c)))).congr (.of_forall fun z => by simp)

private lemma analytic_at_upper_half_plane_eval (hO : valuation_bound_condition_7) (P : Polynomial ℂ) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => upper_half_plane_eval P (ofComplex z)) c := by
  have hf : AnalyticAt ℂ (fun z : ℂ => P.eval (modular_discriminant (ofComplex z))) c := by
    simpa using (analytic_at_modular_discriminant_1 hO hc).aeval_polynomial P
  refine ((analyticAt_const (v := (2 * π * Complex.I)⁻¹)).mul hf.deriv).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hc] with z hz
  simp only [upper_half_plane_eval]
  rw [ofComplex_apply_of_im_pos hz]
  rfl

private lemma modular_family_condition_3.mdifferentiable_apply {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : modular_family_condition_3 F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : MDiff (F X) :=
  (hF.1.1.choose_spec.choose_spec X).1.1

private def matrix_coefficient_condition (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (n : ℕ) (c : ℂ) : Prop :=
  ∀ X, ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝[≠] c, h z = (z - c) ^ n * G X (ofComplex z)

private lemma analytic_at_det_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    {c : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => M z i j) c) :
    AnalyticAt ℂ (fun z => (M z).det) c := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private lemma modular_matrix_extension (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion)
    (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_mem_2232 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_le_6322 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ))
    (h_loc_7251 : ∀ F, modular_family_condition_3 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = upper_half_plane_eval P τ) {τ₂ : ℍ} (h0 : modular_discriminant τ₂ ≠ 0) (h1 : modular_discriminant τ₂ ≠ 1728)
    {c : ℂ} (hc : 0 < c.im) : ∃ n, matrix_coefficient_condition G n c ∧ (c = τ₂ → n = 0) := by
  classical
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
    fun X₀ X => (if X = X₀ then 1 else 0) + (if X = -X₀ then 1 else 0)
  have wed_100 : ∀ X₀ X, v X₀ (-X) = v X₀ X := by
    intro X₀ X
    simp only [v, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]
  choose n F a hF h_loc_15202 using fun X₀ =>
    exists_even_matrix_expansion hW hE hG hS blo_104 h0 h1 (v X₀) (wed_100 X₀)
  choose P hP using fun X₀ i => h_loc_7251 (F X₀ i) (hF X₀ i)
  let M : ℂ → Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) ℂ :=
    fun z X₀ X => ∑ i, a X₀ i * F X₀ i X (ofComplex z) +
      ((if X = X₀ then 1 else 0) - (if X = -X₀ then 1 else 0))
  let Hc : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ → ℂ :=
    fun X₀ z => ∑ i, a X₀ i * upper_half_plane_eval (P X₀ i) (ofComplex z)
  have h_lt_686 : ∀ w : ℂ, 0 < w.im → ∀ X₀ X, AnalyticAt ℂ (fun z => M z X₀ X) w := fun w hw X₀ X =>
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (analytic_at_of_im_pos ((hF X₀ i).mdifferentiable_apply X) hw)).add analyticAt_const
  have h_analytic_40 : ∀ X₀, AnalyticAt ℂ (Hc X₀) c := fun X₀ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analytic_at_upper_half_plane_eval hO _ hc)
  have h_loc_8005 : ∀ z : ℂ, D (ofComplex z) ≠ 0 → ∀ X,
      (M z).det * G X (ofComplex z) = ((M z).updateCol X fun X₀ => Hc X₀ z).det := by
    intro z hDz X
    have hmul : (M z) *ᵥ (fun X => G X (ofComplex z)) = fun X₀ => Hc X₀ z := by
      ext X₀
      simp only [Matrix.mulVec, dotProduct, M, Hc, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, matrix_fourier_transform_S hL h_mem_2232 h_le_6322 hDz, sub_self, add_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP X₀ i _ hDz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    have h2 := congrArg (fun w => (M z).adjugate *ᵥ w) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    have h3 := congrFun h2 X
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at h3
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h3
  have h_loc_6869 : (M τ₂).det ≠ 0 := by
    have : M τ₂ = (2 : ℂ) • 1 := by
      ext X₀ X
      simp only [M, ofComplex_apply, h_loc_15202, v, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases eq_or_ne X X₀ with rfl | h
      · simp only [ite_true]
        ring
      · simp only [h, Ne.symm h, ite_false]
        ring
    rw [this, Matrix.det_smul, Matrix.det_one]
    simp
  have hδ : AnalyticOnNhd ℂ (fun z => (M z).det) {z | 0 < z.im} := fun w hw =>
    analytic_at_det_1 (h_lt_686 w hw)
  have eva_108 := eventually_ne_zero_upper_half_plane hδ τ₂.im_pos h_loc_6869 hc
  obtain ⟨k, w, hw, hwc, h_loc_6396⟩ := (hδ c hc).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    fun h => (h.filter_mono nhdsWithin_le_nhds).and eva_108 |>.exists.elim fun z hz => hz.2 hz.1
  refine ⟨k, fun X => ⟨fun z => ((M z).updateCol X fun X₀ => Hc X₀ z).det / w z, ?_, ?_⟩, ?_⟩
  · refine (analytic_at_det_1 fun i j => ?_).div hw hwc
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact h_analytic_40 i
    · exact h_lt_686 c hc i j
  · filter_upwards [nhdsWithin_le_nhds h_loc_6396, eventually_ne_zero_of_mdiff hD hD0 hc,
      nhdsWithin_le_nhds (hw.continuousAt.eventually_ne hwc)] with z h1 h3 h4
    rw [← h_loc_8005 z h3 X, h1, smul_eq_mul]
    field_simp
  · rintro rfl
    by_contra hk
    have := h_loc_6396.self_of_nhds
    simp only [sub_self, zero_pow hk, zero_smul] at this
    exact h_loc_6869 this

private lemma matrix_transform_of_nonvanishing (hL : matrix_fourier_inversion_and_hyperplane_sum) (hO : valuation_bound_condition_7) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_mem_2232 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_le_6322 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ))
    (h_loc_7251 : ∀ F, modular_family_condition_3 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = upper_half_plane_eval P τ) {c : ℂ} (hc : 0 < c.im) {N k : ℕ} (hk : k < N + 1)
    {φ ψ A : ℂ → ℂ} {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {lam : ℂ} (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c)
    (h_loc_9247 : ψ c ≠ 0) (hφc : ContinuousAt φ c) (hA : ContinuousAt A c)
    (homogeneous_pred : lam * conj (ψ c ^ (N + 1) * A c) = 1)
    (h_loc_11455 : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex (φ z)) = A z * ∑ Y, B X Y * G Y (ofComplex z))
    (h_loc_14253 : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ, (∀ X, v (-X) = v X) →
      (∀ X, ∑ Y, conj (B X Y) * v Y = lam * v X) →
      ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
        (∀ i, modular_family_condition_3 (F i)) ∧
        ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) c = 0) ∧
          iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) c = v X)
    (hN : matrix_coefficient_condition G (N + 1) c) : matrix_coefficient_condition G N c := by
  choose g hg h_le_422 using hN
  have h_loc_14352 := eventually_ne_zero_of_mdiff hD hD0 hc
  have hlead := continuous_simple_zero_quotient (Gc := fun X z => G X (ofComplex z)) hφ hψ h_loc_9247 hφc hA
    (fun X => (hg X).continuousAt) h_le_422 h_loc_11455
  have heven : ∀ X, g (-X) c = g X c := fun X =>
    eq_of_continuous_punctured_eq (hg _).continuousAt (hg X).continuousAt (by
      filter_upwards [h_le_422 (-X), h_le_422 X, h_loc_14352] with z h1 h2 h3
      rw [h1, h2, matrix_fourier_transform_S hL h_mem_2232 h_le_6322 h3])
  have hconj : ∀ X, ∑ Y, conj (B X Y) * conj (g Y c) = lam * conj (g X c) := by
    intro X
    have h := congrArg conj (hlead X)
    simp only [map_mul, map_pow, map_sum] at h homogeneous_pred
    rw [h]
    linear_combination -(∑ Y, conj (B X Y) * conj (g Y c)) * homogeneous_pred
  obtain ⟨n, F, a, hF, h_arg_5859⟩ := h_loc_14253 (fun X => conj (g X c)) (fun X => by simp [heven]) hconj
  choose P hP using fun i => h_loc_7251 (F i) (hF i)
  have h_loc_2977 := analytic_family_common_factor hk (Gc := fun X z => G X (ofComplex z)) hg h_le_422
    (F := fun X z => ∑ i, a i * F i X (ofComplex z))
    (fun X => Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (analytic_at_of_im_pos ((hF i).mdifferentiable_apply X) hc))
    (fun X => (h_arg_5859 X).1) (fun X => (h_arg_5859 X).2)
    (H := fun z => ∑ i, a i * upper_half_plane_eval (P i) (ofComplex z))
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analytic_at_upper_half_plane_eval hO _ hc))
    (by
      filter_upwards [h_loc_14352] with z hz
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP i _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by ring)
  have hγ : ∀ X, g X c = 0 := by
    have h1 : ((∑ X, ‖g X c‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h_loc_2977]
      push_cast
      exact Finset.sum_congr rfl fun X _ => by rw [Complex.conj_mul']
    rw [Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg _] at h1
    simpa using h1
  intro X
  obtain ⟨Q, hQ⟩ := hg X
  refine ⟨dslope (g X) c, ⟨_, hQ.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [h_le_422 X, self_mem_nhdsWithin] with z h1 h2
  rw [dslope_of_ne _ h2, slope_def_field, hγ, h1, div_eq_iff (sub_ne_zero.2 h2)]
  ring

private lemma of_complex_neg_inv {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-z)⁻¹ = ModularGroup.S • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.S • ofComplex z), coe_modular_inversion, ofComplex_apply_of_im_pos hz]

private lemma coe_translation_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

private lemma of_complex_add_one {z : ℂ} (hz : 0 < z.im) :
    ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.T • ofComplex z), coe_translation_smul, ofComplex_apply_of_im_pos hz]

private lemma analytic_modular_reparametrization {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {c : ℂ} {φ A : ℂ → ℂ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hφ : AnalyticAt ℂ φ c) (hinj : Injective φ) (hA : AnalyticAt ℂ A c)
    (h_loc_11455 : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex z) = A z * ∑ Y, B X Y * G Y (ofComplex (φ z)))
    (h : matrix_coefficient_condition G 0 (φ c)) : matrix_coefficient_condition G 0 c := by
  choose g hg h_le_422 using h
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] (φ c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun z hz h => hz (hinj h))
  refine fun X => ⟨fun z => A z * ∑ Y, B X Y * g Y (φ z),
    hA.mul (Finset.analyticAt_fun_sum _ fun Y _ => analyticAt_const.mul ((hg Y).comp hφ)), ?_⟩
  filter_upwards [h_loc_11455 X, htend.eventually (Filter.eventually_all.2 h_le_422)] with z h1 h2
  simp [h1, h2]

private lemma modular_matrix_transform_generators {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_mem_2232 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_loc_10976 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (h_le_6322 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ))
    (h_loc_5913 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (g : SL(2, ℤ)) : ∀ τ : ℍ, matrix_coefficient_condition G 0 (g • τ : ℍ) ↔ matrix_coefficient_condition G 0 τ := by
  classical
  have hS : ∀ τ : ℍ, matrix_coefficient_condition G 0 (ModularGroup.S • τ : ℍ) → matrix_coefficient_condition G 0 τ := fun τ h => by
    rw [coe_modular_inversion] at h
    have hφ : AnalyticAt ℂ (fun z : ℂ => (-z)⁻¹) τ :=
      analyticAt_id.neg.inv (neg_ne_zero.2 τ.ne_zero)
    refine analytic_modular_reparametrization (φ := fun z => (-z)⁻¹) (A := fun z => (-z)⁻¹ ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y)) hφ
      (inv_injective.comp neg_injective) (hφ.pow 2) (fun X => ?_) h
    filter_upwards [eventually_im_pos τ.im_pos, eventually_ne_zero_of_mdiff hD hD0 τ.im_pos]
      with z hz hDz
    have h1 := h_le_6322 X _ ((h_mem_2232 _).1 hDz)
    rw [modular_inversion_twice, coe_modular_inversion, ← of_complex_neg_inv hz] at h1
    rw [h1, ofComplex_apply_of_im_pos hz, Finset.mul_sum]
    simp only [mul_assoc]
  have hT : ∀ τ : ℍ, matrix_coefficient_condition G 0 (ModularGroup.T • τ : ℍ) ↔ matrix_coefficient_condition G 0 τ := fun τ => by
    rw [coe_translation_smul]
    refine ⟨fun h => analytic_modular_reparametrization (φ := fun z => z + 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then (ZMod.stdAddChar X.det)⁻¹ else 0) (by fun_prop)
      (add_left_injective 1) analyticAt_const (fun X => ?_) h, fun h =>
      analytic_modular_reparametrization (φ := fun z => z - 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then ZMod.stdAddChar X.det else 0) (by fun_prop)
      sub_left_injective analyticAt_const (fun X => ?_) (by simpa using h)⟩
    · filter_upwards [eventually_im_pos τ.im_pos, eventually_ne_zero_of_mdiff hD hD0 τ.im_pos]
        with z hz hDz
      have eva_108 : ZMod.stdAddChar X.det ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
      simp [-ModularGroup.sl_moeb, of_complex_add_one hz, h_loc_5913 X _ hDz, eva_108]
    · have hc : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
      filter_upwards [eventually_im_pos hc,           eventually_ne_zero_of_mdiff hD hD0 hc] with z hz hDz
      have h1 := of_complex_add_one (z := z -          1) (by simpa using hz)
      rw [sub_add_cancel] at h1
      rw [h1] at hDz
      simp [-ModularGroup.sl_moeb, h1, h_loc_5913 X _ ((h_loc_10976 _).2 hDz)]
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun τ => ⟨hS τ, fun h => hS _ (by rwa [modular_inversion_twice])⟩
    · exact hT
  | one => simp
  | mul x y _ _ hx hy => exact fun τ => by rw [mul_smul, hx, hy]
  | inv x _ hx => exact fun τ => by rw [← hx, smul_inv_smul]

private lemma discriminant_invariant_of_continuous (hO : valuation_bound_condition_7) (τ : ℍ) {φ ψ : ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (τ : ℂ), φ z - τ = (z - τ) * ψ z) (hψ : ContinuousAt ψ τ) (h_loc_9247 : ψ τ ≠ 0)
    (hφc : ContinuousAt φ τ)
    (hj : ∀ z : ℂ, 0 < z.im → modular_discriminant (ofComplex (φ z)) = modular_discriminant (ofComplex z)) :
    ψ τ ^ (if modular_discriminant τ = 0 then 3 else if modular_discriminant τ = 1728 then 2 else 1) = 1 := by
  have h := hO τ
  set n : ℕ := if modular_discriminant τ = 0 then 3 else if modular_discriminant τ = 1728 then 2 else 1 with hn
  have h_loc_11950 : analyticOrderAt (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ) τ = n := by
    rw [h, hn]
    split_ifs <;> rfl
  obtain ⟨g, hg, mem_bot_of_is_algebraic, hfg⟩ :=
    ((analytic_at_modular_discriminant_1 hO τ.im_pos).sub analyticAt_const).analyticOrderAt_eq_natCast.1 h_loc_11950
  have key := continuous_simple_zero_quotient (ι := Unit) (N := n) (A := fun _ => 1) (B := fun _ _ => 1)
    (Gc := fun _ z => (modular_discriminant (ofComplex z) - modular_discriminant τ)⁻¹) (g := fun _ z => (g z)⁻¹) hφ hψ h_loc_9247 hφc
    continuousAt_const (fun _ => hg.continuousAt.inv₀ mem_bot_of_is_algebraic) (fun _ => by
      filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z h1 h2
      have h3 : (z - τ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h2)
      simp only [Pi.sub_apply, smul_eq_mul] at h1
      rw [h1, mul_inv, mul_inv_cancel_left₀ h3])
    (fun _ => (eventually_im_pos τ.im_pos).mono fun z hz => by simp [hj z hz]) ()
  simpa [mem_bot_of_is_algebraic] using key.symm

open scoped Manifold in
theorem modular_residue_estimate_1 (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hR : modular_torsion_square_and_cube) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D)
    (hD0 : ∃ τ, D τ ≠ 0) (h_loc_9608 : ∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ)
    (h_mem_2232 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_loc_10976 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (h_le_6322 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ))
    (h_loc_5913 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (h_loc_7251 : ∀ F, modular_family_condition_3 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = upper_half_plane_eval P τ) :
    ∃ G' : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, (∀ X, MDiff (G' X)) ∧ ∀ X τ, D τ ≠ 0 → G' X τ = G X τ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Complex.exp (2 * π * Complex.I / 3) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ρ 3 := by
    simpa [hρ] using Complex.isPrimitiveRoot_exp 3 three_ne_zero
  have h_le_5372 : ρ ^ 3 = 1 := hprim.pow_eq_one
  have h_le_2977 : ρ ^ 2 + ρ + 1 = 0 := by
    rw [← hprim.geom_sum_eq_zero (by norm_num)]
    simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  have h_lt_393 : 0 < ρ.im := by
    rw [hρ, show 2 * π * Complex.I / 3 = (2 * π / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h_le_5827 : ρ + 1 ≠ 0 := fun h => by simp [eq_neg_of_add_eq_zero_left h] at h_lt_393
  have h_loc_24607 : -ρ / (ρ + 1) = ρ ^ 2 := by
    rw [div_eq_iff h_le_5827]
    linear_combination -h_le_5372 - h_le_2977
  have h_loc_14758 : conj ρ = ρ ^ 2 := by
    rw [← Complex.inv_eq_conj (hprim.norm'_eq_one three_ne_zero)]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h_le_5372)
  have hI : 0 < Complex.I.im := by simp
  have h_loc_17302 : ∀ᶠ z in 𝓝 Complex.I, (-z)⁻¹ - Complex.I = (z - Complex.I) * (-Complex.I / z) := by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with z hz
    field_simp
    linear_combination -Complex.I_sq
  have h_loc_24539 : ContinuousAt (fun z => -Complex.I / z) Complex.I :=
    continuousAt_const.div continuousAt_id Complex.I_ne_zero
  have h_mem_2316 : ContinuousAt (fun z : ℂ => (-z)⁻¹) Complex.I :=
    continuousAt_id.neg.inv₀ (neg_ne_zero.2 Complex.I_ne_zero)
  have h_loc_1838 : -Complex.I / Complex.I = -1 := by rw [neg_div, div_self Complex.I_ne_zero]
  have h_loc_3382 : ∀ᶠ z in 𝓝 ρ, (-(z + 1))⁻¹ - ρ = (z - ρ) * (-ρ / (z + 1)) := by
    filter_upwards [(by fun_prop : ContinuousAt (· + 1) ρ).eventually_ne h_le_5827] with z hz
    field_simp
    linear_combination -h_le_2977
  have h_loc_3755 : ContinuousAt (fun z => -ρ / (z + 1)) ρ := continuousAt_const.div (by fun_prop) h_le_5827
  have h_le_4880 : ContinuousAt (fun z : ℂ => (-(z + 1))⁻¹) ρ :=
    ContinuousAt.inv₀ (by fun_prop) (neg_ne_zero.2 h_le_5827)
  have h_lt_505 : ρ ^ 2 ≠ 0 := pow_ne_zero _ (hprim.ne_zero three_ne_zero)
  have hST : ∀ z : ℂ, 0 < z.im →
      ofComplex (-(z + 1))⁻¹ = ModularGroup.S • ModularGroup.T • ofComplex z := fun z hz => by
    rw [of_complex_neg_inv (by simpa using hz), of_complex_add_one hz]
  have h_le_8357 : ∀ (g : SL(2, ℤ)) τ, modular_discriminant (g • τ) = modular_discriminant τ := fun g τ =>
    ((h_mem_1851.2 τ _).2 ⟨g, rfl⟩).symm
  have h_le_1637 : modular_discriminant ⟨_, hI⟩ = 1728 := by
    have := discriminant_invariant_of_continuous hO ⟨_, hI⟩ h_loc_17302 h_loc_24539 (by simp [h_loc_1838]) h_mem_2316 fun z hz => by
      rw [of_complex_neg_inv hz, h_le_8357]
    simp only [h_loc_1838] at this
    by_contra h1
    rw [ite_eq_right h1] at this
    split_ifs at this <;> norm_num at this
  have h_loc_12681 : modular_discriminant ⟨_, h_lt_393⟩ = 0 := by
    have := discriminant_invariant_of_continuous hO ⟨_, h_lt_393⟩ h_loc_3382 h_loc_3755 (h_loc_24607 ▸ h_lt_505) h_le_4880 fun z hz => by
      rw [hST z hz, h_le_8357, h_le_8357]
    simp only [h_loc_24607] at this
    by_contra h1
    rw [ite_eq_right h1, ← pow_mul, hprim.pow_eq_one_iff_dvd] at this
    split_ifs at this <;> norm_num at this
  obtain ⟨τ₂, hτ₂⟩ := h_mem_1851.1 1
  have hdesc : ∀ c : ℂ, 0 < c.im → (∀ N, matrix_coefficient_condition G (N + 1) c → matrix_coefficient_condition G N c) → matrix_coefficient_condition G 0 c := by
    intro c hc h
    obtain ⟨n, hn, -⟩ := modular_matrix_extension hL hW hE hG hS blo_104 hO hD hD0 h_mem_2232 h_le_6322 h_loc_7251 (τ₂ := τ₂)
      (by simp [hτ₂]) (by norm_num [hτ₂]) hc
    exact Nat.decreasingInduction (fun N _ => h N) hn n.zero_le
  have h_loc_16748 : matrix_coefficient_condition G 0 Complex.I := by
    refine hdesc _ hI fun N => matrix_transform_of_nonvanishing hL hO hD hD0 h_mem_2232 h_le_6322 h_loc_7251 hI (k := N % 2)
      (Nat.lt_succ_of_le (Nat.mod_le N 2)) (A := fun z => z ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y)) (lam := (-1) ^ (N % 2))
      h_loc_17302 h_loc_24539 (by simp [h_loc_1838]) h_mem_2316 (by fun_prop) ?_ (fun X => ?_) fun v wed_100 hU =>
        even_matrix_weight_relation hW hE hG hS blo_104 hR hO hp _ (Nat.mod_lt N two_pos) v wed_100
          fun X => ?_
    · rw [h_loc_1838, Complex.I_sq, ← neg_one_pow_eq_pow_mod_two, pow_succ]
      simp [← mul_pow]
    · filter_upwards [eventually_im_pos hI, eventually_ne_zero_of_mdiff hD hD0 hI] with z hz hDz
      rw [of_complex_neg_inv hz, h_le_6322 X _ hDz, Finset.mul_sum, ofComplex_apply_of_im_pos hz]
      simp only [mul_assoc]
    · rw [← hU X, matrix_transform, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have h_loc_21298 : matrix_coefficient_condition G 0 ρ := by
    refine hdesc _ h_lt_393 fun N => matrix_transform_of_nonvanishing hL hO hD hD0 h_mem_2232 h_le_6322 h_loc_7251 h_lt_393 (k := N % 3)
      (Nat.lt_succ_of_le (Nat.mod_le N 3)) (A := fun z => (z + 1) ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * ZMod.stdAddChar Y.det)
      (lam := ρ ^ (2 * (N % 3))) h_loc_3382 h_loc_3755 (h_loc_24607 ▸ h_lt_505) h_le_4880 (by fun_prop) ?_ (fun X => ?_)
      fun v wed_100 hU => hρ ▸ even_matrix_function_bound hW hE hG hS blo_104 hR hO hp _
        (Nat.mod_lt N three_pos) v wed_100 fun X => ?_
    · have h1 : ρ + 1 = -ρ ^ 2 := by linear_combination h_le_2977
      rw [h_loc_24607, h1, neg_sq, map_mul, map_pow, map_pow, map_pow, map_pow, h_loc_14758]
      simp only [← pow_mul, ← pow_add]
      rw [hprim.pow_eq_one_iff_dvd]
      omega
    · filter_upwards [eventually_im_pos h_lt_393, eventually_ne_zero_of_mdiff hD hD0 h_lt_393]
        with z hz hDz
      rw [hST z hz, h_le_6322 X _ ((h_loc_10976 _).1 hDz), Finset.mul_sum, coe_translation_smul]
      simp only [h_loc_5913 _ _ hDz, mul_assoc]
      rw [ofComplex_apply_of_im_pos hz]
    · rw [← hρ, ← hU X, matrix_transform, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have szp_100 : ∀ τ : ℍ, matrix_coefficient_condition G 0 τ := fun τ => by
    by_cases h0 : modular_discriminant τ = 0
    · obtain ⟨g, rfl⟩ := (h_mem_1851.2 _ τ).1 (h_loc_12681.trans h0.symm)
      exact (modular_matrix_transform_generators hD hD0 h_mem_2232 h_loc_10976 h_le_6322 h_loc_5913 g _).2 h_loc_21298
    by_cases h1 : modular_discriminant τ = 1728
    · obtain ⟨g, rfl⟩ := (h_mem_1851.2 _ τ).1 (h_le_1637.trans h1.symm)
      exact (modular_matrix_transform_generators hD hD0 h_mem_2232 h_loc_10976 h_le_6322 h_loc_5913 g _).2 h_loc_16748
    obtain ⟨n, hn, form_nonneg_of_mem⟩ := modular_matrix_extension hL hW hE hG hS blo_104 hO hD hD0 h_mem_2232 h_le_6322 h_loc_7251 h0 h1 τ.im_pos
    exact form_nonneg_of_mem rfl ▸ hn
  choose h hh h_le_6588 using szp_100
  simp only [pow_zero, one_mul] at h_le_6588
  have heq : ∀ X τ, D τ ≠ 0 → h τ X τ = G X τ := fun X τ hτ => by
    simpa using eq_of_continuous_punctured_eq (hh τ X).continuousAt
      (UpperHalfPlane.mdifferentiableAt_iff.1 (h_loc_9608 X τ hτ)).continuousAt (h_le_6588 τ X)
  refine ⟨fun X τ => h τ X τ, fun X τ => UpperHalfPlane.mdifferentiableAt_iff.2 ?_, heq⟩
  refine (hh τ X).differentiableAt.congr_of_eventuallyEq ?_
  rw [← nhdsNE_sup_pure]
  refine eventually_sup.2 ⟨?_, by simp⟩
  filter_upwards [h_le_6588 τ X, eventually_ne_zero_of_mdiff hD hD0 τ.im_pos] with z h1 h2
  rw [h1, Function.comp_apply, heq X _ h2]

end Corollaries_1
