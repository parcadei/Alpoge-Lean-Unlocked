module
public import P.DifferentialCoverTransform_M59972
public import P.UniformizationRowSum_M31066
public import P.GoodIndicesCardBound_M51902
public import P.IdempotentGlueMul_M99591
public import P.OneLeParameterProduct_M29101
public import P.NumberFieldCoordinateConditions_M81766

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def ideal_residue_encoding (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b x), optional_coordinate_row Ω x)

theorem ideal_norm_root_bound {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : ResidueRepresentativeBound b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_loc_14661 : 𝔫 ≠ ⊥) (h_arg_11354 : 𝔫 ≤ Ideal.span {π}) {GradedDomain : ℝ}
    (h_loc_5131 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ GradedDomain) (h_loc_15998 : 1 ≤ GradedDomain) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_lt_35 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (h_mem_2487 : 1 ≤ Ω)
    {q polynomial_ideal_point_set_condition : ℕ} [NeZero q] [NeZero polynomial_ideal_point_set_condition] {X'' : characteristic_locus → mem_of_coordinate_extension D q} {Y₀ : characteristic_locus → mem_of_coordinate_extension D polynomial_ideal_point_set_condition} (hU : siegel_uniformization_1 (exi_114 X'' Y₀)) :
    let X : characteristic_locus → mem_of_coordinate_extension D q := fun ω => X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q + R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition + GradedDomain / Ω)
    ∃ (C : characteristic_locus → ℕ) (Y' : characteristic_locus → mem_of_coordinate_extension D polynomial_ideal_point_set_condition), observable_relation C (exi_114 X'' Y₀) ∧ Indep C X'' ∧ observable_relation Y' (exi_114 X Y₀) ∧
      observable_relation Y₀ (exi_114 X Y') ∧ siegel_uniformization_1 (exi_114 X Y') ∧
      ∃ (f : mem_of_coordinate_extension D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition → mem_of_coordinate_extension D q × ℕ),
        thi_100 (fun ω => f (X'' ω, C ω) ≠ (ideal_residue_encoding b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        thi_100 (fun ω => g (ideal_residue_encoding b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have h_mem_518 : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) h_mem_518) hR
  have tan_101 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_1030 : 0 < polynomial_ideal_point_set_condition := Nat.pos_of_ne_zero (NeZero.ne polynomial_ideal_point_set_condition)
  have h_linIndep_14 : Indep X'' Y₀ := (uniform_pair_iff.1 hU).2.2
  have h_loc_19617 : siegel_uniformization_1 X'' := (uniform_pair_iff.1 hU).1
  let e1 : mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition ≃ mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition :=
    { toFun := fun p => (p.1 - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b p.2), p.2)
      invFun := fun p => (p.1 + basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_loc_20589 : siegel_uniformization_1 (exi_114 X Y₀) := hU.comp (uniform_fibers_of_equiv e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * GradedDomain ≤ t ∧ (t : ℝ) < c * GradedDomain + 1 :=
    ⟨⌈c * GradedDomain⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases h_loc_18065 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      IdealEstimates.one_le_parameter_product hc1 (by linarith) h_loc_15998 ht' h_mem_2487 (by omega) tan_101 h_ne_zero_1030
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      h_linIndep_14.symm.mono (fun _ _ _ => rfl) (FiniteMeasureModels.random_variable_relation_refl X''),
      FiniteMeasureModels.coordinate_pair_relation _ _, FiniteMeasureModels.coordinate_pair_relation _ _, h_loc_20589, fun _ => 0, fun _ => 0,
      (FiniteMeasureModels.event_weight_le_one _).trans h1, (FiniteMeasureModels.event_weight_le_one _).trans h1⟩
  obtain ⟨rep, hrep, h_arg_7641⟩ := hb.differential_cover_transform h_loc_14661
  have h_le_2995 : ∀ r, basis_coordinate_size b (rep r) ≤ t := by
    intro r
    have h1 : (basis_coordinate_size b (rep r) : ℝ) ≤ t :=
      (h_arg_7641 r).trans ((mul_le_mul_of_nonneg_left h_loc_5131 (by linarith)).trans ht)
    exact_mod_cast h1
  have h_loc_11804 : (Fintype.card (mem_of_coordinate_extension D polynomial_ideal_point_set_condition) : ℝ) = (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D := by
    simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
  have h_loc_12785 : ∀ x : mem_of_coordinate_extension D q, ∃ (H : mem_of_coordinate_extension D polynomial_ideal_point_set_condition → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : mem_of_coordinate_extension D polynomial_ideal_point_set_condition ≃ Fin (Fintype.card (mem_of_coordinate_extension D polynomial_ideal_point_set_condition)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (IdealEstimates.residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (IdealEstimates.int_100 b π 𝔫 Ω x y) ∧
          J (H y) = IdealEstimates.int_100 b π 𝔫 Ω x y ∧ I (IdealEstimates.int_100 b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (mem_of_coordinate_extension D polynomial_ideal_point_set_condition) := by
    intro x
    have hg := IdealEstimates.ideal_norm_root_estimate hb hπ h_loc_14661 h_arg_11354 h_loc_5131 h_loc_15998 hR h_lt_35 ht h_loc_18065 (polynomial_ideal_point_set_condition := polynomial_ideal_point_set_condition) x
    dsimp only at hg
    obtain ⟨hs1, hsa, hlo_133, h_loc_9509⟩ := hg
    exact good_indices_card_bound (IdealEstimates.int_100 b π 𝔫 Ω x) (IdealEstimates.residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x) hs1 hsa hlo_133
      (by rw [h_loc_11804]; exact h_loc_9509)
  choose H I J h_mem_1351 h_loc_15855 using h_loc_12785
  choose E hE using h_mem_1351
  let spe_100 : mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition ≃ mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition :=
    { toFun := fun p => (p.1, p.2 + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition ≃ mem_of_coordinate_extension D q × Fin (Fintype.card (mem_of_coordinate_extension D polynomial_ideal_point_set_condition)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : characteristic_locus → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : characteristic_locus → mem_of_coordinate_extension D polynomial_ideal_point_set_condition := fun ω => Y₀ ω + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π (X ω))
  have hW : thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (X ω) ≠ IdealEstimates.combine_integral_coordinates b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * exists_uniform_adjoint_residual_bound b (Y₀ ω))) :=
      h_linIndep_14.mono (FiniteMeasureModels.random_variable_relation_refl X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * exists_uniform_adjoint_residual_bound b (Y₀ ω)) = -(π * exists_uniform_adjoint_residual_bound b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, basis_coordinate_size b (-(π * exists_uniform_adjoint_residual_bound b (Y₀ ω))) ≤ ⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : basis_coordinate_size b (-(π * exists_uniform_adjoint_residual_bound b (Y₀ ω))) = basis_coordinate_size b (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)) := by
        simp [basis_coordinate_size]
      rw [hneg]
      have h1 := hb.basis_coordinate_size_mul_le π (exists_uniform_adjoint_residual_bound b (Y₀ ω))
      have h2 : (basis_coordinate_size b (exists_uniform_adjoint_residual_bound b (Y₀ ω)) : ℝ) ≤ polynomial_ideal_point_set_condition := by exact_mod_cast (residual_coordinate_size_lt b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (ModularIntegration.frame_matrix_mul_apply_mono_1 ?_) (modular_shift_error_bound b h_loc_19617 hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = translate_coordinates b (X'' ω) (-(π * exists_uniform_adjoint_residual_bound b (Y₀ ω))) := by
      show X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)) = X'' ω + basis_coordinates_mod b q (-(π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))
      rw [← coordinates_eq_basis_mod, ← coordinates_eq_basis_mod, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [IdealEstimates.combine_integral_coordinates, sub_eq_add_neg]
  have hF : thi_100 (fun ω => ¬ (IdealEstimates.residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t (X'' ω) (IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition → Prop := fun p =>
      ¬ (IdealEstimates.residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t p.1 (IdealEstimates.int_100 b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = IdealEstimates.int_100 b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (IdealEstimates.int_100 b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := FiniteMeasureModels.uniform_event_pullback_eq hU P
    refine (le_of_eq hpr).trans ?_
    unfold complex_function_condition_2.thi_100
    have hp1 := Fintype.card_pos (α := mem_of_coordinate_extension D q)
    have hp2 := Fintype.card_pos (α := mem_of_coordinate_extension D polynomial_ideal_point_set_condition)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : mem_of_coordinate_extension D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : mem_of_coordinate_extension D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : mem_of_coordinate_extension D q, (2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (mem_of_coordinate_extension D polynomial_ideal_point_set_condition) :=
          Finset.sum_le_sum fun x _ => h_loc_15855 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_le_1119 : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => h_loc_14661 (Ideal.absNorm_eq_zero_iff.1 h))
  have h_le_1248 : thi_100 _ ≤ τ₀ := (ModularIntegration.measure_or_le _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact IdealEstimates.weierstrass_bound_of_root_heights hc1 hdc hR1 h_loc_15998 h_le_1119 ht ht' h_loc_18065 tan_101 h_ne_zero_1030))
  let f : mem_of_coordinate_extension D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition := fun p =>
    (IdealEstimates.normalize_residue_exponents (J p.1 p.2),
      basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b p.1 - IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (IdealEstimates.normalize_residue_exponents (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition → mem_of_coordinate_extension D q × ℕ := fun p =>
    (basis_coordinates_mod b q (IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω p.1 + π * exists_uniform_adjoint_residual_bound b p.2),
      I (basis_coordinates_mod b q (IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω p.1 + π * exists_uniform_adjoint_residual_bound b p.2)) (IdealEstimates.integral_residue_coordinates p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (ModularIntegration.frame_matrix_mul_apply_mono_1 ?_) h_le_1248,
    le_trans (ModularIntegration.frame_matrix_mul_apply_mono_1 ?_) h_le_1248⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have double_le_scaled_pow : siegel_uniformization_1 (exi_114 X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (uniform_fibers_of_equiv Φ)
    refine (uniform_pair_iff.1 double_le_scaled_pow).2.2.symm.mono ?_ (FiniteMeasureModels.random_variable_relation_refl X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.integral_coordinate_lift_2 b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniform_fibers_of_equiv e1)).comp (uniform_fibers_of_equiv spe_100)
  · intro ω eva_108
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, blo_104, hI⟩ := hc
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := IdealEstimates.bounded_residue_representative_estimate b hπ h_arg_11354 hrep h_le_2995 h_mem_2487 (X'' ω) (Y₀ ω) hw
    apply eva_108
    show (IdealEstimates.normalize_residue_exponents (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b (X'' ω) -
        IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (IdealEstimates.normalize_residue_exponents (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (ideal_residue_encoding b 𝔫 Ω (X ω), Y' ω)
    rw [blo_104]
    exact Prod.ext dot_product_singleton_words ad_cube_apply_eq_ad_apply.symm
  · intro ω eva_108
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, blo_104, hI⟩ := hc
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := IdealEstimates.bounded_residue_representative_estimate b hπ h_arg_11354 hrep h_le_2995 h_mem_2487 (X'' ω) (Y₀ ω) hw
    apply eva_108
    have hY' : Y' ω = basis_coordinates_mod b polynomial_ideal_point_set_condition (IdealEstimates.adjusted_uniformizer π (exists_uniform_adjoint_residual_bound b (X'' ω) -
        IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (IdealEstimates.normalize_residue_exponents (IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := ad_cube_apply_eq_ad_apply
    have hr : ideal_residue_encoding b 𝔫 Ω (X ω) = IdealEstimates.normalize_residue_exponents (IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω)) := dot_product_singleton_words.symm
    have hx : basis_coordinates_mod b q (IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (ideal_residue_encoding b 𝔫 Ω (X ω)) + π * exists_uniform_adjoint_residual_bound b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact number_field_polynomial_data_2 hgd
    have hl : IdealEstimates.integral_residue_coordinates (ideal_residue_encoding b 𝔫 Ω (X ω)) = IdealEstimates.int_100 b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (basis_coordinates_mod b q (IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (ideal_residue_encoding b 𝔫 Ω (X ω)) + π * exists_uniform_adjoint_residual_bound b (Y' ω)),
      I (basis_coordinates_mod b q (IdealEstimates.idempotent_glue_mul b 𝔫 rep Ω (ideal_residue_encoding b 𝔫 Ω (X ω)) + π * exists_uniform_adjoint_residual_bound b (Y' ω)))
        (IdealEstimates.integral_residue_coordinates (ideal_residue_encoding b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end com_125.Field
