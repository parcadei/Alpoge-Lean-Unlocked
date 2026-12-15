import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace dedekind_condition_of_valuation

variable {L : Type} [Field L]

theorem finite_span_of_theta_translates {S : FiniteFieldFamily L} (hC : Bou_101) (E : ∀ i, CartierDivisor L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ galois_double_theta_translate L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (galois_double_theta_translate L (E i)) := fun i => hC.field_algebra_condition_18 L (S.K i) (E i)
  let f : (∀ i, galois_double_theta_translate L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (galois_double_theta_translate L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end dedekind_condition_of_valuation

theorem dedekind_condition_of_valuation : matrix_row_condition_of_dedekind := by
  intro k h_loc_19244 h_ne_79 h_loc_12608 hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG h_loc_21703
  obtain ⟨-, h_loc_2182, h_arg_7430, h_arg_5699, -, -⟩ := h_ne_79 L Ω F t ht X b S M hM G hG
  have hK : M.toResidueValuationFamily.NormalLevelSubgroup b.1 := k.normal_level_of_local_section ht hM
  have hC := k.has_100
  have hMod : IntegralProjectiveFamily X b.1 M := k.relation_height_data ht X hM
  have hV := hM.toCompatibleValuationReductions
  have log_height_le_of_size_bound : ∀ i, ∃ c : Ω, b.1 c = coordinate_value_sup M G i := by
    intro i
    have := hC.algebraic_field_condition_1 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (Place_1 L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((h_loc_2182 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using log_height_le_of_size_bound
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => h_arg_7430 i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have h_ne_zero_619 : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = coordinate_value_sup M G i := fun i => by rw [hsF, hV.ext, hs]
  have h_loc_17600 : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / coordinate_value_sup M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have eval2_smul_of_is_homogeneous : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have h_loc_2787 : ∀ β γ : S.monodromy_comparison_condition, (γ = β ∨ γ = S.adj_100 β) → M.v β.1 (G γ) = coordinate_value_sup M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((h_loc_2182 _).2.2.1).symm
    · have h := (h_loc_2182 (S.adj_100 β)).2.2.2
      rw [S.pointwise_refl_eq_1] at h
      exact h.symm
  have h_loc_17015 : ∀ β γ : S.monodromy_comparison_condition, (γ = β ∨ γ = S.adj_100 β) → coordinate_divisor M G β.1 β.2 = -M.height_estimate_of_quartic_duplication Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (h_loc_2182 _).1
    · have h := (h_loc_2182 (S.adj_100 β)).2.1
      rw [S.pointwise_refl_eq_1] at h
      exact h
  have hu : ∀ β γ : S.monodromy_comparison_condition, (γ = β ∨ γ = S.adj_100 β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, h_loc_2787 β γ hγ, hvs, mul_inv_cancel₀ (h_arg_7430 _)]
  have h_loc_6837 : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.ad_mul_vec_eq_zero_map i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have h_loc_11950 : ∀ β γ : S.monodromy_comparison_condition, (γ = β ∨ γ = S.adj_100 β) →
      β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (G γ * (sF β.1)⁻¹)) = -coordinate_divisor M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [eval2_smul_of_is_homogeneous]; exact hu β γ hγ
    rw [h_loc_17015 β γ hγ, neg_neg, hK.eq_dehomogenization_of_homogeneous_iff β (G γ) _ h1, eval2_smul_of_is_homogeneous]
  have h_le_2234 : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.finrank_le_sum_local_contributions 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ galois_double_theta_translate L (coordinate_divisor M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.algebraic_field_condition_1 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (Place_1 L (S.K i))
    refine ⟨?_, (hC.algebraic_extension_condition_1 L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.reduce_prime_pow_mul i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.finrank_le_sum_local_contributions (-coordinate_divisor M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (h_loc_11950 ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (hf P).2 h2
      rwa [zero_add] at this
  have h_mem_1089 : ∀ q ∈ galois_double_theta_translate Ω (height_ratio_le M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ valuation_admissible_set M G := by
    intro q hq wed_100
    refine (h_arg_5699 q).mpr ⟨hq, ?_⟩
    unfold valuation_norm
    refine Finset.sup_le fun i _ => ?_
    rw [← h_loc_17600]
    exact wed_100 i
  let : LinearOrder S.monodromy_comparison_condition := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, h_loc_3320⟩ : ∃ σ : S.monodromy_comparison_condition → S.monodromy_comparison_condition, (∀ β, σ β = β ∨ σ β = S.adj_100 β) ∧
      ∀ β, σ (S.adj_100 β) = σ β :=
    ⟨fun β => min β (S.adj_100 β), fun β => min_choice _ _, fun β => by
      show min (S.adj_100 β) (S.adj_100 (S.adj_100 β)) = min β (S.adj_100 β)
      rw [S.pointwise_refl_eq_1, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.monodromy_comparison_condition, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, h_loc_2787 β _ (hσ β), div_self (h_arg_7430 _)]
  have hlo_102 : ∀ β : S.monodromy_comparison_condition, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.reduce_prime_pow_mul β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (h_ne_zero_619 _)]
  have h_ne_zero_669 : ∀ β, γ' β ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (γ' β) = coordinate_divisor M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := h_loc_6837 _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hn, h_loc_11950 β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ galois_double_theta_translate L (coordinate_divisor M G i)) →
      (∀ β ∈ S.filtration_data_of_injective_cast, M.ev β (f β.1 / G (σ β)) = M.ev (S.adj_100 β) (f (S.adj_100 β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.ReciprocalAffineCharts 1 (coordinate_divisor M G) γ' := by
    intro f hf exi_115
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.adj_100 β).2.val (M.red (S.adj_100 β).1 (f (S.adj_100 β).1 * (sF (S.adj_100 β).1)⁻¹) * γ' (S.adj_100 β))
    rw [hlo_102 β _ (hf β.1).1, hlo_102 (S.adj_100 β) _ (hf _).1, h_loc_3320, one_mul]
    exact exi_115 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.ReciprocalAffineCharts 1 (coordinate_divisor M G) γ') :=
    ⟨_, rfl⟩
  have h_mem_1007 : Module.Finite L U := by
    rw [hU]
    exact dedekind_condition_of_valuation.finite_span_of_theta_translates hC (coordinate_divisor M G) _ fun q hq => hq.1
  have h_finite_114 : FiniteDimensional Ω (galois_double_theta_translate Ω (height_ratio_le M G)) := hC.field_algebra_condition_18 Ω F _
  have hfin : FiniteDimensional Ω (galois_double_theta_translate Ω (X.K - height_ratio_le M G)) := hC.field_algebra_condition_18 Ω F _
  have h_loc_1676 := k.form.submodule_field_condition_1 L S 1 (coordinate_divisor M G) γ' T (one_mul 1) (fun β _ => h_ne_zero_669 β) h_loc_21703.1 h_loc_21703.2.1
    h_loc_21703.2.2
  rw [← hU] at h_loc_1676
  have h_loc_10644 : ∀ q ∈ galois_double_theta_translate Ω (height_ratio_le M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq wed_100
    have hms := h_mem_1089 q hq wed_100
    have h_loc_21244 : ∀ β, q / G β ∈ M.Pol_101 β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => h_le_2234 i q fun P =>
      ⟨(h_loc_21244 ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (h_loc_21244 ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.Pol_101 β := by
      rcases hσ β with e | e <;> rw [e]
      · exact h_loc_21244 β
      · rw [← M.atlas_invariant_under_adjoint]
        exact h_loc_21244 _
    exact hMod.reduction_val_transport (fun c hc => b.modular_multiplier_eq_one hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (h_ne_zero_619 i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (galois_double_theta_translate Ω (height_ratio_le M G)) U hsne
    inferInstance h_mem_1007 h_loc_10644
  have h_loc_4634 := hC.chart_compatibility Ω F X (height_ratio_le M G)
  have exists_weighted_homogeneous_monic_relation := (h_loc_12608 L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (coordinate_divisor M G i).finrank_adjoin_le_card_of_galois_labels - S.d i) =
      2 * (height_ratio_le M G).finrank_adjoin_le_card_of_galois_labels - (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, exists_weighted_homogeneous_monic_relation]
    rfl
  rw [hsum] at h_loc_1676
  have h1 := hR.1
  have hK0 : finrank Ω (galois_double_theta_translate Ω (X.K - height_ratio_le M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (galois_double_theta_translate Ω (height_ratio_le M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh exi_115 => ?_⟩
  have h_loc_425 : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ galois_double_theta_translate L (coordinate_divisor M G i) :=
    fun i => h_le_2234 i (h i) fun P =>
      (((h_loc_19244 L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h h_loc_425 fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact exi_115 β hβ
    · have := exi_115 (S.adj_100 β) (S.adjoint_mem_iff.mpr hβ)
      rw [S.pointwise_refl_eq_1] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, h_mem_1089 q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.red_sub (hq' i).1 (h_loc_425 i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (h_loc_425 i).1
  have hlt := (hV.ad_mul_vec_eq_zero_map i _ hle).mp hr
  rw [h_loc_17600] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (h_arg_7430 i))).mp hlt

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
