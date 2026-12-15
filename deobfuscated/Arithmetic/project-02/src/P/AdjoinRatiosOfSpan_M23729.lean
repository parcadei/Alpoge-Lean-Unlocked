import P.ModelLiftingPrinciples_M96061
import P.LogHeightNatCastLeFinrankMulLog_M35698
import P.ResidueCongrMul_M63986

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition.ArithmeticPolynomial_3

theorem adjoin_ratios_of_span {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (hΔ : Δ.projective_tuple_condition_1 m τ f) :
    f 0 ≠ 0 ∧ AlgebraicIndependent k fun l : Fin p => f l.succ / f 0 := by
  obtain ⟨-, ⟨h0, g, hg, hgf⟩, -⟩ := hΔ
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ : PluriForm_1 k K p m) ≠ 0 := by
    intro h
    apply h0
    simp [exists_joint_modular_model, h]
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by
    intro h
    apply h0
    simp [exists_joint_modular_model, h]
  refine ⟨eq_zero_of_rat_mul_integral, ?_⟩
  convert hg using 1
  funext l
  have h1 := hgf l
  simp only [exists_joint_modular_model, smul_smul] at h1
  rw [div_eq_iff eq_zero_of_rat_mul_integral]
  exact smul_left_injective K hT h1

theorem independent_ratio_specialization {K₀ : Type} [Field K₀] [CharZero K₀] {p M : ℕ} {τ₀ : Fin p → K₀}
    (hτ : IsTranscendenceBasis ℚ τ₀) (f₀ : Fin (p + 1) → K₀) (eq_zero_of_rat_mul_integral : f₀ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0) (x : Fin (M + 1) → K₀) :
    ∃ (G : Finset K₀) (C₃ C₄ : ℝ), 0 ≤ C₃ ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₀ F),
      (∀ a ∈ G, a ∈ z.A) → (∀ q : ℚ, (q : K₀) ∈ z.A ∧ z.val q = q) →
        logHeight (fun i => z.val (x i)) ≤ C₃ * logHeight (fun i => z.val (f₀ i)) + C₄ * finrank ℚ F := by
  classical
  set g : Fin p → K₀ := fun l => f₀ l.succ / f₀ 0
  choose N R hlead hrel using fun i => exists_integral_polynomial_relation hτ hind (x i)
  choose A E hE h_loc_3018 using fun (i : Fin (M + 1)) (j : Fin (N i + 2)) => exists_log_height_bound_aeval_1 (R i j)
  refine ⟨Finset.univ.image f₀ ∪ {(f₀ 0)⁻¹} ∪ Finset.univ.image x ∪
      Finset.univ.image (fun i => (aeval g (R i (Fin.last _)))⁻¹),
    ∑ i, ∑ j, E i j * p, ∑ i, (Real.log (N i + 1) + ∑ j, A i j),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (Nat.cast_nonneg p), ?_⟩
  intro F _ _ z hG hq
  have hf : ∀ j, f₀ j ∈ z.A := fun j => hG _ (by simp)
  have h_mem_1003 : (f₀ 0)⁻¹ ∈ z.A := hG _ (by simp)
  have hx : ∀ i, x i ∈ z.A := fun i => hG _ (by simp)
  have hli : ∀ i, (aeval g (R i (Fin.last _)))⁻¹ ∈ z.A := fun i => hG _ (by simp)
  have has_independent_restrictions : ∀ l, g l = f₀ l.succ * (f₀ 0)⁻¹ := fun l => div_eq_mul_inv _ _
  have hgA : ∀ l, g l ∈ z.A := fun l => by
    rw [has_independent_restrictions]
    exact z.A.mul_mem (hf _) h_mem_1003
  set H := logHeight fun i => z.val (f₀ i)
  have height_cons_one_le_sum : z.val (f₀ 0) * z.val (f₀ 0)⁻¹ = 1 := by
    rw [← residue_congr_mul z (hf 0) h_mem_1003, mul_inv_cancel₀ eq_zero_of_rat_mul_integral, val_100]
  have h_loc_6259 : ∀ l, z.val (g l) = z.val (f₀ l.succ) / z.val (f₀ 0) := fun l => by
    rw [has_independent_restrictions, residue_congr_mul z (hf _) h_mem_1003, eq_div_iff (left_ne_zero_of_mul_eq_one height_cons_one_le_sum), mul_assoc,
      mul_comm (z.val (f₀ 0)⁻¹), height_cons_one_le_sum, mul_one]
  have hgh : ∀ l, logHeight₁ (z.val (g l)) ≤ H := fun l => by
    rw [h_loc_6259, logHeight₁_div_eq_logHeight]
    have : ![z.val (f₀ l.succ), z.val (f₀ 0)] = (fun i => z.val (f₀ i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (z.val (g l)) ≤ p * H := by
    calc _ ≤ ∑ _l : Fin p, H := Finset.sum_le_sum fun l _ => hgh l
      _ = p * H := by simp
  have hi : ∀ i, logHeight₁ (z.val (x i)) ≤
      (∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F := by
    intro i
    have hc := fun j => specialize_mv_polynomial z hq g hgA (R i j)
    have h_loc_22248 := residue_sum_pow_eq_zero z _ (x i) (fun j => (hc j).1) (hx i) (hrel i)
    have h_loc_8320 := specialization_bound_of_alg_size z (hlead i) (hc _).1 (hli i)
    have h1 := log_height_root_le _ _ h_loc_8320 h_loc_22248
    have h2 := log_height_le_sum_log_height fun j => z.val (aeval g (R i j))
    have h3 : ∀ j, logHeight₁ (z.val (aeval g (R i j))) ≤ finrank ℚ F * A i j + E i j * p * H := fun j => by
      rw [(hc j).2, ← totalWeight_eq_finrank]
      calc _ ≤ _ := h_loc_3018 i j F fun l => z.val (g l)
        _ ≤ totalWeight F * A i j + E i j * (p * H) := by gcongr; exact hE i j
        _ = _ := by ring
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [totalWeight_eq_finrank] at h1
    linarith
  calc logHeight (fun i => z.val (x i)) ≤ ∑ i, logHeight₁ (z.val (x i)) := log_height_le_sum_log_height _
    _ ≤ ∑ i, ((∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

end w_arith.dyadic_derivation_condition.ArithmeticPolynomial_3

namespace w_arith.dyadic_derivation_condition

open ArithmeticPolynomial_3

theorem arithmetic_polynomial_core_property : bombieri_lang_variant_of_frames_and_identity := by
  classical
  intro frames polynomial_identity_condition_holds absolute_value_condition_23 k K _ _ _ _ Y Δ p m τ f hΔ ε hε
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, ι, h, τ₀, f₀, hB⟩ := polynomial_identity_condition_holds k K Y Δ p m τ f hΔ
  obtain ⟨r, u, G₁, C₁, hu, h_mem_1663⟩ := absolute_value_condition_23 k K Y Δ p m τ f P ι h τ₀ f₀ hΔ hB
  obtain ⟨-, -, hf, h_loc_21296, -⟩ := hB
  obtain ⟨h_arg_2373, h_loc_16180⟩ := adjoin_ratios_of_span Δ hΔ
  have eq_zero_of_rat_mul_integral : f₀ 0 ≠ 0 := fun h0 => h_arg_2373 (by rw [← hf 0, h0, map_zero])
  have hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0 := by
    have h1 : AlgebraicIndependent ℚ fun l : Fin p => f l.succ / f 0 :=
      h_loc_16180.restrictScalars (algebraMap ℚ k).injective
    apply AlgebraicIndependent.of_comp ι.toRatAlgHom
    convert h1 using 1
    funext l
    simp [hf, map_div₀]
  subst h
  obtain ⟨G₀, C₃, C₄, h_loc_13037, hbound⟩ := independent_ratio_specialization h_loc_21296 f₀ eq_zero_of_rat_mul_integral hind P.x
  set ε' := ε / ((1 + ε) * (m * C₃ + 1)) with h_arg_2527
  have h_lt_825 : 0 < (m : ℝ) * C₃ + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h_loc_13037
    linarith
  have hε' : 0 < ε' := by positivity
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => hu β (by
    unfold AbcStatement_1.Pair.der_117
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r) u hu0 hu ε' hε'
  refine ⟨G₁ ∪ (G₀ ∪ G₂).image ι, fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨(1 + ε) * (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d), fun F _ _ _ hd z hG h_loc_22265 => ?_⟩
  have h_loc_24641 : ∀ a : k, algebraMap k K a ∈ z.A := fun a => by
    by_contra hn
    have h1 := h_loc_22265 a
    rw [valuation_zero_of_not_mem z hn] at h1
    have ha : a = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).mp h1.symm
    exact hn (by rw [ha, map_zero]; exact z.A.zero_mem)
  have h_loc_11889 : ∀ q : ℚ, (q : K) ∈ z.A ∧ z.val q = q := fun q => by
    have e : (q : K) = algebraMap k K (q : k) := (map_ratCast _ q).symm
    refine ⟨e ▸ h_loc_24641 q, ?_⟩
    rw [e, h_loc_22265, map_ratCast]
  set z' := pull ι z
  have hq' : ∀ q : ℚ, (q : P.K) ∈ z'.A ∧ z'.val q = q := fun q => by
    have e : ι q = q := map_ratCast ι q
    refine ⟨show ι q ∈ z.A from e ▸ (h_loc_11889 q).1, ?_⟩
    rw [pull_val_apply, e, (h_loc_11889 q).2]
  have h_loc_6204 : ∀ a ∈ G₀ ∪ G₂, a ∈ z'.A := fun a ha => show ι a ∈ z.A from
    hG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ι ha))
  have hG₁ : ∀ a ∈ G₁, a ∈ z.A := fun a ha => hG _ (Finset.mem_union_left _ ha)
  obtain ⟨a, b, hH⟩ := h_mem_1663 F z hG₁ h_loc_22265
  have h_le_5518 := hC₂ F hd z' (fun g hg => h_loc_6204 g (Finset.mem_union_right _ hg)) (fun q => (hq' q).1) a b
  have hX := hbound F z' (fun g hg => h_loc_6204 g (Finset.mem_union_left _ hg)) hq'
  simp only [z', pull_val_apply, hf] at h_le_5518 hX
  rw [hd] at hH hX
  set H := logHeight fun i => z.val (f i)
  set X := logHeight fun i => z.val (ι (P.x i))
  set B := Δ.projective_height fun i => z.val (Y.x i)
  set L := Real.log |(discr F : ℝ)|
  have h_ne_zero_173 : 0 ≤ H := logHeight_nonneg _
  have hB0 : 0 ≤ B := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : (1 + ε) * (m * ε' * C₃) ≤ ε := by
    have e : (1 + ε) * (m * ε' * C₃) = ε * (m * C₃) / (m * C₃ + 1) := by
      rw [h_arg_2527]
      field_simp
    rw [e, div_le_iff₀ h_lt_825]
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left h_le_5518 hm0
  have spe_100 := mul_le_mul_of_nonneg_left hX (mul_nonneg hm0 hε'.le)
  have finite_prime_condition_of_max_valuation_diff : H ≤ m * ε' * C₃ * H + (m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d) + m * B := by nlinarith
  have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right hδ h_ne_zero_173
  have eval_zero_combination_eq_sq := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff (by linarith : (0 : ℝ) ≤ 1 + ε)
  have hK : m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d ≤
      (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d) * (1 + L) := by
    have shifted_commutator_sandwich_eq_zero : m * ε' * C₄ * d ≤ m * ε' * |C₄| * d := by
      have := le_abs_self C₄
      have := mul_nonneg (mul_nonneg hm0 hε'.le) has_matrix_derivative_at_ratio
      nlinarith
    have mul_106 : m * C₂ ≤ m * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hm0
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : C₁ * d ≤ |C₁| * d := mul_le_mul_of_nonneg_right (le_abs_self C₁) has_matrix_derivative_at_ratio
    have scaled_product_le_scaled_sq : 0 ≤ m * ε' * |C₄| * d := by positivity
    have connected_invariant_open_comparison : 0 ≤ |C₁| * d := by positivity
    nlinarith [mul_nonneg scaled_product_le_scaled_sq h_lt_325, mul_nonneg connected_invariant_open_comparison h_lt_325, mul_le_mul_of_nonneg_right mul_106 (by linarith : (0 : ℝ) ≤ 1 + L)]
  have h_loc_14860 := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end w_arith.dyadic_derivation_condition
