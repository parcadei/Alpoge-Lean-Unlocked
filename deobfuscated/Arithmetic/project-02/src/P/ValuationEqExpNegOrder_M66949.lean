import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace Span

theorem is_unit_at_iff_valuation_eq_one {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem exists_commuting_lattice_unit {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra eva_108
  simp only [not_exists, not_and] at eva_108
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (eva_108 i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem valuation_eq_exp_neg_order {k K : Type} [Field k] [Field K] [Algebra k K] (P : Place_1 k K) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h0, hn]

theorem uniformizer_derivative_order {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : Bou_101)
    (Φ : Frame k K) (P : Place_1 k K) {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) :
    Φ.D z ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.field_extension_condition_11 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, valuation_eq_exp_neg_order] at hz
      exact absurd hz (by norm_num)
    · rw [hC.field_algebra_condition k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.continuous_polynomial_eq k K z hnc
  have hD := hC.field_algebra_condition_10 k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem mv_polynomial_condition_holds_3 : multivariate_polynomial_condition_11 := by
  intro hK hLK h_loc_7245 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : Bou_101 := hK.has_100
  obtain ⟨-, -, -, h_loc_2874, -, h_loc_3002⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (galois_double_theta_translate Ω (height_ratio_le M G)) := hC.field_algebra_condition_18 Ω F (height_ratio_le M G)
  obtain ⟨r, e, hlo_136, h_loc_1051⟩ := h_loc_3002 (galois_double_theta_translate Ω (height_ratio_le M G)) inferInstance
  have he : ∀ k, e k ∈ valuation_admissible_set M G := fun k => by
    rw [h_loc_2874]
    refine ⟨by rw [← hlo_136]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := h_loc_1051 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have h_loc_16179 : ∀ φ ∈ valuation_admissible_set M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [h_loc_2874] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hlo_136]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := h_loc_1051 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have h_loc_12586 := hLK.relative_function_field_iff_valuation_patch_cover L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, h_loc_19591, -, h_loc_7541⟩ := hR β
  have hO : ∀ f ∈ valuation_admissible_set M G, f / G β ∈ M.Pol_101 β := fun f hf => hf β
  have is_unit_of_not_dvd_1 : ∀ a ∈ M.Pol_101 β, M.ev β a ≠ 0 → (comparison_valuation_ring M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((h_loc_7541 a ha).2.2.2).1 h
    exact (Span.is_unit_at_iff_valuation_eq_one _ (h_loc_7541 a ha).1).1 ⟨h0, (h_loc_7541 a⁻¹ hi).1⟩
  have h_mem_352 : ∀ a ∈ M.Pol_101 β, (comparison_valuation_ring M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.Pol_101 β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.is_unit_at_iff_valuation_eq_one _ (h_loc_7541 a ha).1).2 h
    exact ⟨h0, (h_loc_7541 a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, exi_115⟩ := (h_loc_12586 β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, h_loc_9882⟩ := h_loc_16179 φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← h_loc_9882, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have h_mem_525 := is_unit_of_not_dvd_1 _ (hO φ hφ) (by rw [exi_115]; exact one_ne_zero)
  rw [hsum] at h_mem_525
  obtain ⟨k, -, hk⟩ := Span.exists_commuting_lattice_unit (comparison_valuation_ring M β) Finset.univ _ _ (fun j _ => h_loc_19591 _ (hc j))
    (fun j _ => (h_loc_7541 _ (hO _ (he j))).1) h_mem_525
  obtain ⟨matrix_comparison_of_local_data, h_loc_15953⟩ := h_mem_352 _ (hO _ (he k)) hk
  have h_le_7055 : e k ≠ 0 := (div_ne_zero_iff.1 matrix_comparison_of_local_data).1
  rw [inv_div] at h_loc_15953
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), h_le_7055, h_loc_15953, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have h_mem_52 : ∀ x ∈ M.Pol_101 β, ∀ y ∈ M.Pol_101 β, x * y ∈ M.Pol_101 β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have h_loc_13384 : ∀ f ∈ valuation_admissible_set M G, f / e k ∈ M.Pol_101 β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact h_mem_52 _ (hO f hf) _ h_loc_15953
  have h_le_267 : ∀ o ∈ M.Pol_101 β, M.gen X β * X.D o ∈ M.Pol_101 β := fun o ho =>
    (((h_loc_7245 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, h_loc_11950, -⟩ := (h_loc_12586 β).2 hd
  obtain ⟨c₂, hc₂, h_arg_14492⟩ := h_loc_16179 φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.Pol_101 β := h_loc_13384 _ hφ₂
  have h_loc_8144 : M.gen X β * X.D (φ₂ / e k) ∈ M.Pol_101 β := h_le_267 _ hψ
  have hw : (comparison_valuation_ring M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.toCompatibleValuationReductions
    have to_homogeneous_elimination_data := hM.par β
    obtain ⟨-, h_loc_3456, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have h_loc_4404 := ((hK.loc.local_finite_submodule_condition L Ω F t hB X b).1 _ _ h_loc_3456).2
    have hrd := hK.loc.local_finite_submodule L Ω F t hB X b S M hM
    have has_independent_restrictions : ∀ a ∈ M.Pol_101 β, β.2.finrank_le_sum_local_contributions 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (h_loc_7541 a ha).1).2
    have h_loc_19112 : M.red β.1 1 = 1 := by simpa using hV.map_algebra_map_eq_algebra_map_residue β.1 1
    have hu : e k / G β ∈ M.Pol_101 β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.reduce_prime_pow_mul _ _ _ h_loc_15953.2.1 hu.2.1, h1, h_loc_19112]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have h_loc_1628 : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.intermediate_field_polynomial_condition_holds_6 L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.valuation_pow_degree_le_of_total_degree_le (1 : S.K β.1) = 0 := by
        simpa using hC.field_algebra_condition L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (has_independent_restrictions _ h_loc_15953).resolve_left hx0
      have h4 := (has_independent_restrictions _ hu).resolve_left hy0
      omega
    have h_le_170 : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.valuation_eq_exp_neg_order] at h_loc_11950
      exact absurd h_loc_11950 (by norm_num)
    have h_loc_16424 : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.reduce_prime_pow_mul _ _ _ (hO _ hφ₂).2.1 h_loc_15953.2.1, hC.intermediate_field_polynomial_condition_holds_6 L (S.K β.1) β.2 _ _ h_le_170 hx0, h_loc_11950,
        h_loc_1628, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (h_loc_4404 _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (h_loc_4404 _).trans to_homogeneous_elimination_data.1.2.1
    have h_le_1793 : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [AnalyticLocalSection.cusp_norm_bounds] using hrd β.1 _ hψ.2.1
    have h_loc_7462 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [AnalyticLocalSection.cusp_norm_bounds] using hrd β.1 _ to_homogeneous_elimination_data.1.2.1
    obtain ⟨h_arg_6461, h_loc_20481⟩ := Span.uniformizer_derivative_order hC (S.X β.1) β.2 h_loc_16424
    obtain ⟨h_le_6896, h_loc_6066⟩ := Span.uniformizer_derivative_order hC (S.X β.1) β.2 to_homogeneous_elimination_data.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => h_le_6896 (by
      rw [← h_loc_7462, h, zero_div]
      exact (hV.ad_mul_vec_eq_zero_map _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [AnalyticLocalSection.gen, hβ]
    have h_loc_2200 : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have h_loc_10644 : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← h_le_1793, ← h_loc_7462, h_loc_2200]
      exact hV.reduce_prime_pow_mul _ _ _ h_loc_8144.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => h_arg_6461 (by rw [h_loc_10644, h, zero_mul])
    have h_loc_15033 : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.intermediate_field_polynomial_condition_holds_6 L (S.K β.1) β.2 _ _ hw0 h_le_6896
      rw [← h_loc_10644] at h1
      omega
    refine is_unit_of_not_dvd_1 _ h_loc_8144 fun h0 => ?_
    have h1 := hC.field_extension_condition_31 L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have h_le_1830 : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← h_arg_14492, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [h_le_1830] at hw
  obtain ⟨j, -, hj⟩ := Span.exists_commuting_lattice_unit (comparison_valuation_ring M β) Finset.univ _ _ (fun j _ => h_loc_19591 _ (hc₂ j))
    (fun j _ => (h_loc_7541 _ (h_le_267 _ (h_loc_13384 _ (he j)))).1) hw
  obtain ⟨hj0, h_loc_19761⟩ := h_mem_352 _ (h_le_267 _ (h_loc_13384 _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    h_le_267 _ (h_loc_13384 _ (he j)), h_loc_19761⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
