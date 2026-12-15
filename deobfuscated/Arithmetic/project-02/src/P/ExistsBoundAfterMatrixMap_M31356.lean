import P.ExistsColumnChoiceForDetProduct_M90629

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 NumberField
open scoped ENNReal

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem projective_image_valuation_subring_condition.exi_108 {X : ProjectiveImageCriterion L K} {Y : ProjectiveImageCriterion L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.exists_chart_for_parameter_fiber c ↔ e a ∈ X.exists_chart_for_parameter_fiber b)
    {O : ValuationSubring K} (hO : projective_image_valuation_subring_condition X O) : projective_image_valuation_subring_condition Y (O.comap (e : K' →+* K)) := by
  obtain ⟨eva_108, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.exists_chart_for_parameter_fiber c →+* X.exists_chart_for_parameter_fiber b :=
    ((e : K' →+* K).comp (Y.exists_chart_for_parameter_fiber c).val.toRingHom).codRestrict (X.exists_chart_for_parameter_fiber b) fun a => (hc a).1 a.2
  refine ⟨fun ht => eva_108 (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def eventually_siegel_family_estimate (X : ProjectiveImageCriterion L K) : ProjectiveImageCriterion L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  integral_comparison_eq := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.integral_comparison_eq, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem mem_chart_transport (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (eventually_siegel_family_estimate e X).exists_chart_for_parameter_fiber b ↔ e a ∈ X.exists_chart_for_parameter_fiber b := by
  have h : (eventually_siegel_family_estimate e X).exists_chart_for_parameter_fiber b = (X.exists_chart_for_parameter_fiber b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem projective_image_valuation_subring_condition.eventually_siegel_family_estimate {X : ProjectiveImageCriterion L K} {O : ValuationSubring K} (hO : projective_image_valuation_subring_condition X O) :
    projective_image_valuation_subring_condition (eventually_siegel_family_estimate e X) (O.comap (e : K' →+* K)) :=
  hO.exi_108 (Y := ValuedFieldExtensions_1.eventually_siegel_family_estimate e X) e fun b => ⟨b, mem_chart_transport e X b⟩

end Transport

section tensor_valuation_set
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem regularity_comap_joint_model (differentials : CosetPolynomialFamily) (chain : ProjectiveKobayashiChain) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : IsRegularOn_1 L n m
      (W.comap (e.symm : K →+* E) : Set K) (exists_joint_modular_model L m (fun i => (τ i : K)) (g : K))) :
    IsRegularOn_1 L n m (W : Set E) (exists_joint_modular_model L m τ g) := by
  obtain ⟨h_loc_16134, -, exi_115⟩ := differentials L K n
  obtain ⟨D, hD⟩ := h_loc_16134 (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, exi_115⟩ := exi_115 m D
  have bounded_field_representation_one : row_100 D (fun i => (τ i : K)) = 1 := by
    rw [row_100, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, row_100 D (y s r) = j s r := fun s r => by simpa only [hs, bounded_field_representation_one, mul_one] using hj' s r D
  have com_102 := congrArg ev hsum
  simp only [exists_joint_modular_model, map_smul, map_sum, exi_115, bounded_field_representation_one, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at com_102
  have h_loc_16179 : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using com_102)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [exists_joint_modular_model, smul_smul, hj, MultilinearMap.map_smul_univ, h_loc_16179, Finset.sum_smul]

theorem joint_model_valuation_transfer (differentials : CosetPolynomialFamily) (chain : ProjectiveKobayashiChain) {X : ProjectiveImageCriterion L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : pluriform_measure_condition X μ (exists_joint_modular_model L m (fun i => (τ i : K)) (g : K))) :
    pluriform_measure_condition (eventually_siegel_family_estimate e X) (restricted_valuation_mass X μ E) (exists_joint_modular_model L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.exi_108 e.symm fun b => ⟨b, fun a => by
    rw [mem_chart_transport e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [comap_valuation_lt_one_iff_2, comap_valuation_le_iff_7] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.localized_indicator_weight_sub_eq)
  · rw [exists_joint_modular_model, smul_smul] at hreg ⊢
    refine regularity_comap_joint_model e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem integral_condition_of_projective_image (X : ProjectiveImageCriterion L K) : projective_image_compatibility_1 X (eventually_siegel_family_estimate e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.eventually_siegel_family_estimate e

omit [CharZero L] in
theorem projective_polynomial_image_condition.polynomial_condition_of_transport {X : ProjectiveImageCriterion L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : projective_polynomial_image_condition X (eventually_siegel_family_estimate e X) G P) : finite_projective_points_off_zero_locus G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end tensor_valuation_set

theorem field_extension_of_polynomial_and_ideal_bounds (differentials : CosetPolynomialFamily) (chain : ProjectiveKobayashiChain) (intermediate_field_condition_80 : extension_condition_for_valuations)
    (valued_field_algebra_criterion : derivation_det_integral_valuation_condition) (finite : polynomial_image_of_admissible_values) (rings : admissible_vector_of_finite_place_coordinates) : projective_valuation_condition_5 := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have h_le_902 : differential_coordinate_condition Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, intermediate_field_condition_80 L K X Δ n n m E _ _ _ b q z ι hΔ (integral_condition_of_projective_image e he X) hτ'
        (joint_model_valuation_transfer e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, h_loc_23661, hfin⟩ := finite L K X Δ n m E (eventually_siegel_family_estimate e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((valued_field_algebra_criterion L K X Δ n n m _ _ hΔ).1 h_le_902)
  refine ⟨G, g, hG, fun h0 => h_loc_23661 ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).polynomial_condition_of_transport e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (number_field_top_fg F)).polynomial_condition_of_transport e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end w_arith.ValuedFieldExtensions_1
