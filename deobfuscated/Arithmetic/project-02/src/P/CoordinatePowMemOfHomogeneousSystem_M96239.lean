import P.AdmissibleSubobjectAction_M14858
import P.ValuationEqExpNegOrder_M32220
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset IntermediateField
open scoped NNReal Classical

namespace IntermediateFieldFinsupp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem coordinate_pow_mem_of_homogeneous_system (hC : Bou_101) (hA : ValuationNormMeanHypotheses) (t : Ω) (hb : TrivialPolynomialReduction L t) :
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => min 0 (eta_100 (b.1 t))) ∧ mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => min 0 (eta_100 (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : IterateUpperBound L t, B.1 = ⊥ := ⟨IterateUpperBound.box_parametrization_bot, rfl⟩
  obtain ⟨h_loc_13642, π, -, -, h_mem_1340, h_arg_8246, -⟩ := hM.exists_finsupp_finite_place_exponents B
  have exc_101 : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, exc_101⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have h_ne_zero_502 : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.algebraic_relation L B.1 t₀ h_ne_zero_502
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : Place_1 L B.1 => ((min 0 (P.valuation_pow_degree_le_of_total_degree_le t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : Place_1 L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.valuation_pow_degree_le_of_total_degree_le t₀) : ℤ) : ℝ) := fun P => rfl
  have h_loc_24996 : (fun b : AbsoluteValueExtensionPoint L t => min 0 (eta_100 (b.1 t))) = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover B := by
    funext b
    have hu := ((hM.eventually_norm_sub_fderiv_le_second_variable B b).1)
    rw [hψ, show eta_100 (b.1 t) = _ from h_mem_1340 b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [h_loc_24996]
  refine ⟨(h_arg_8246 ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(h_arg_8246 ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.divisor_degree_1 L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [is_unit_of_matrix_base_change]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have h_loc_14970 : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have h_loc_7102 : (hol_100 L t₀).divisor_degree_1 = 1 := by rw [hpd]; exact_mod_cast h_loc_14970
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (hol_100 L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hC.algebraic_relation h_ne_zero_502] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold CartierDivisor.divisor_degree_1 at h_loc_7102
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at h_loc_7102
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(hol_100 L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, holomorphic_order_eq_valuation_exponent hC.algebraic_relation h_ne_zero_502]
    push_cast
    rcases le_total 0 (P.valuation_pow_degree_le_of_total_degree_le t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(hol_100 L t₀ P)) = 1 := h_loc_7102
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end IntermediateFieldFinsupp

theorem modular_independence_field_support : modular_coordinate_condition_1 := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨hle_103, π, -, -, -, h_arg_8246, h_loc_12275⟩ := hM.exists_finsupp_finite_place_exponents N
  have h_loc_4764 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, h_loc_4764⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq L N.1 ⟨t, h_loc_4764⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, h_loc_4764⟩, D, hD⟩
  let ψ : Place_1 L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have h_loc_23792 : iff_exists_bounded_block_data N = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    funext b
    show iff_exists_bounded_block_data N b = ((X.K (π b) : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N
    rw [h_loc_12275 X rfl b]; rfl
  have hs : Isn_100 (iff_exists_bounded_block_data N) := by rw [h_loc_23792]; exact (h_arg_8246 ψ).1
  obtain ⟨hps, projection_intertwines_matrix⟩ := IntermediateFieldFinsupp.coordinate_pow_mem_of_homogeneous_system hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : AbsoluteValueExtensionPoint L t => 1 - b.exists_adjoin_coeffs_of_valuation_cover N) =
      iff_exists_bounded_block_data N - (2 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => min 0 (eta_100 (b.1 t)) := by
    funext b; simp only [iff_exists_bounded_block_data, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : Isn_100 ((2 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => min 0 (eta_100 (b.1 t))) :=
    Isn_100.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold IterateUpperBound.analytic_growth_of_local_bounds
  rw [h1, hM.valuation_extension_condition_77.fg_adjoin_and_is_transcendence_basis hM.both hs h2s, hM.valuation_extension_condition_77.smul 2 _ hps, projection_intertwines_matrix]
  ring

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
