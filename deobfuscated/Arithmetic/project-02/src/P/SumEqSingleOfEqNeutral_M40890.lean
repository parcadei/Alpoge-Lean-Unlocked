import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Matrix

namespace IsSubadditiveDegree

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def weighted_vector_norm (b : AbsoluteValueExtensionPoint L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem sum_eq_single_of_eq_neutral (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem valued_family_of_single (b : AbsoluteValueExtensionPoint L t) :
    valued_family_condition b.1 (weighted_vector_norm b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [sum_eq_single_of_eq_neutral]
  rfl

theorem span_single_eq_top_1 : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem bounded_coordinate_subspace : is_bounded_subspace (weighted_vector_norm (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, span_single_eq_top_1, valued_family_of_single b⟩, IterateUpperBound.box_parametrization_bot, s, _, span_single_eq_top_1, ?_,
    ⟨1, one_ne_zero, fun b _ => valued_family_of_single b⟩⟩
  intro γ b b' hm a
  rw [sum_eq_single_of_eq_neutral, sum_eq_single_of_eq_neutral]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem polynomial_size_of_nonsingular_coordinates (exi_136 : ValuationActionHypotheses L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : Isn_100 fun b : AbsoluteValueExtensionPoint L t => eta_100 (weighted_vector_norm b v)) : bivariate_polynomial_size (weighted_vector_norm (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, parabolic_automorphism_of_scale⟩ := exi_136.product (v a) ha
  have hle : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (weighted_vector_norm b v)) ≤ fun b => eta_100 (b.1 (v a)) := fun b =>
    fin_104 (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := exi_136.valuation_extension_condition_77.mono exi_136.both hs hsa hle
  unfold bivariate_polynomial_size
  linarith

theorem weighted_height_le_finrank_mul (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) {U : Submodule Ω (Fin s → Ω)} :
    weighted_subspace_height (weighted_vector_norm (L := L) (t := t)) U ≤ 0 := by
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  have dl := k.valuation_group_data.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : is_bounded_subspace weighted_vector_norm U := dl.sub _ ⊤ U bounded_coordinate_subspace le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (compact_chart_density_gluing Ω (weighted_vector_norm b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [compact_chart_density_gluing, multiplier_one]
    unfold weighted_subspace_height
    simp only [h1]
    exact (exi_136.valuation_extension_condition_77.exists_bounded_local_ideal_expansion).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → weighted_subspace_height (weighted_vector_norm (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, wed_100, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (polynomial_size_of_nonsingular_coordinates exi_136 h0 (dl.line _ U v hU wed_100 h0).1)
  have hq : weighted_subspace_height (weighted_vector_norm (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end IsSubadditiveDegree

open IsSubadditiveDegree in
theorem valued_matrix_submodule_criterion : valuation_extension_condition_157 := by
  intro k h_mem_504 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  have dl := k.valuation_group_data.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨h_arg_2430, h_gt_6, -⟩ := h_mem_504 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set h_ge_6 : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with h_arg_14073
  set U' := U.comap f with h_arg_9456
  have h_loc_12483 : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have h_loc_6096 : is_bounded_subspace ν U' := dl.sub _ ⊤ U' hν le_top
  have h_loc_18678 : is_bounded_subspace h_ge_6 U' := dl.sub _ ⊤ U' h_arg_2430 le_top
  have h1 : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f ⊤) U = weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f U') U := by
    refine weighted_subspace_height_congr fun b y hy => ?_
    unfold exists_factor_cyclic_quotient
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, wed_100, rfl⟩
      exact ⟨v, show f v ∈ U from wed_100 ▸ hy, wed_100, rfl⟩
    · rintro ⟨v, -, wed_100, rfl⟩
      exact ⟨v, trivial, wed_100, rfl⟩
  have h2 := (dl.derivation_ratio_eq_shift ν f U' h_loc_6096).2
  rw [h_loc_12483] at h2
  have h3 := dl.map_le h_ge_6 weighted_vector_norm f U' (fun _ => 1) h_loc_18678 (h_loc_12483 ▸ (k.valuation_group_data.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U bounded_coordinate_subspace le_top)
    (fun _ => one_pos) (by simp only [multiplier_one]; exact nonsingular_zero_1)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : mul_volume_ball_le_lintegral_of_circle_average (fun _ : AbsoluteValueExtensionPoint L t => eta_100 1) = 0 := by
    simp only [multiplier_one]
    exact exi_136.valuation_extension_condition_77.exists_bounded_local_ideal_expansion
  rw [hm1, mul_zero, add_zero, h_loc_12483] at h3
  have h4 := weighted_height_le_finrank_mul (L := L) (t := t) k hB (U := U)
  have h5 : weighted_subspace_height h_ge_6 (U' ⊓ LinearMap.ker f) = weighted_subspace_height ν (U' ⊓ LinearMap.ker f) := by
    refine weighted_subspace_height_congr fun b v wed_100 => ?_
    have height_cons_one_le_sum : Ξ *ᵥ v = 0 := by simpa [hf] using wed_100.2
    simp [h_arg_14073, height_cons_one_le_sum]
  obtain ⟨module_condition_of_valuation_and_aut, hde⟩ := dl.drop_eq ν h_ge_6 U' h_loc_6096 h_loc_18678
  have abv_100 : (fun b => drop (ν b) (h_ge_6 b) U') ≤ local_log_height ν Ξ := fun b => by
    have := (k.valuation_group_data.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).period_pair_comparison (h_ge_6 b) (ν b) ⊤ U' 1
      (h_arg_2430.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [multiplier_one, mul_zero, sub_zero] at this
    show drop (ν b) (h_ge_6 b) U' ≤ drop (ν b) (h_ge_6 b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := exi_136.valuation_extension_condition_77.mono exi_136.both module_condition_of_valuation_and_aut h_gt_6 abv_100
  rw [h1, h2]
  linarith


end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
