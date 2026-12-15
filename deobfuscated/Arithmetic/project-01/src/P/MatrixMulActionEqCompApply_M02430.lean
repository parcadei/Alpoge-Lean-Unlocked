import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry.DifferentialMatrices

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def scaled_witness_card_factorial (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g M)).factorial

private theorem polynomial_complexity_pos {M : ℕ} (hM : 0 < M) : 0 < scaled_witness_card_factorial g M := by
  unfold scaled_witness_card_factorial; have := Nat.factorial_pos (Fintype.card (FiniteRelationWitnesses g M)); positivity

private theorem polynomial_complexity_even (g M : ℕ) : Even (scaled_witness_card_factorial g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g M)).factorial, by unfold scaled_witness_card_factorial; ring⟩

private theorem matrix_mul_action_eq_comp_apply (hL2 : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hQ⟩ := hL2 g
  have hmul : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := by
    ext i j; simp [exists_derivation_over_algebraic_extension, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (commuting_matrix_polynomial_relation δ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation γ).1]

private theorem matrix_action_mem_of_maps_le (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1

private theorem arithmetic_action_neg_1 (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, h1, hQ⟩ := hL2 g
  have hneg : exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 := by ext i j; simp [exists_derivation_over_algebraic_extension]
  have hm1 : (-1 : upper_half_plane_relation g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem den_neg_1 (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem evaluation_scalar_power_identity {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hB : Base g M c 𝒯) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (eva_108 : number_field_evaluation_estimate M τ ≠ 0) {s : ℂ}
    (hs : number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) = s • number_field_evaluation_estimate M τ) :
    s ^ (2 * scaled_witness_card_factorial g M) = (den γ.1 τ).det ^ scaled_witness_card_factorial g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * number_field_evaluation_estimate M τ (π i) = t * ζ i * number_field_evaluation_estimate M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, number_field_evaluation_estimate M τ i ≠ 0 := by
    by_contra! h0; exact eva_108 (funext h0)
  have h_loc_11490 : ∀ m : ℕ, s ^ m * number_field_evaluation_estimate M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * number_field_evaluation_estimate M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (FiniteRelationWitnesses g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have int_109 : (∏ j ∈ Finset.range (Fintype.card (FiniteRelationWitnesses g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := h_loc_11490 (Fintype.card (FiniteRelationWitnesses g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show scaled_witness_card_factorial g M = 8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g M)).factorial from rfl]
  generalize (Fintype.card (FiniteRelationWitnesses g M)).factorial = n at hsn' int_109 ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' int_109
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, int_109]; ring

private theorem modular_form_transform_estimate (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (GermExpressionBound g)} {k : ℕ} {f : WittCoordinateLift g → ℂ} (hΓ : Over Γ M) (hf : IsForm_1 Γ k f)
    {γ : GermExpressionBound g} (hγ : γ ∈ trace_span_of_paired_scalars g M) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    f (arithmeticAction_1 γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (arithmeticAction_1 γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.symplectic_phase_eq γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : GermExpressionBound g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', arithmetic_action_neg_1 hL2 γ hτ, den_neg_1, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem im_sub_scalar_pos_semidef {c : ℝ} (hc : 0 < c) {τ : WittCoordinateLift g} (hτ : Med_100 c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem exists_modular_form_bound (hL2 : nondegenerate_matrix_conditions) (h_loc_2888 : LieComparisonWitness) (hA2 : binary_lie_comparison_property) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} {k : ℕ} {f : WittCoordinateLift g → ℂ} (hΓ : Over Γ M) (hf : IsForm_1 Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ exi_130 g, ‖f τ‖ ≤ C * ‖number_field_evaluation_estimate M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, h_loc_10644, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, h_mem_1416⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) := Fintype.ofFinite _
  choose C hC using fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hτ
  have hh : ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ ∈ trace_span_of_paired_scalars g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : arithmeticAction_1 γ.1 τ ∈ exi_130 g := hγ.1
  have hX := matrix_mul_action_eq_comp_apply hL2 ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ γ hτ
  have h1 : ‖f (arithmeticAction_1 (((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases modular_form_transform_estimate hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (im_sub_scalar_pos_semidef hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (h_mem_1416 _ ((h_loc_2888 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have h_le_745 : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have h_loc_1940 := norm_nonneg (den ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹.1 (arithmeticAction_1 γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹.1 (arithmeticAction_1 γ.1 τ)).det‖ = E at h2 h4 h_loc_1940
  have hE : E * δ ^ 2 ≤ D * ‖number_field_evaluation_estimate M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖number_field_evaluation_estimate M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (arithmeticAction_1 ((QuotientGroup.mk γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out)⁻¹.1
          (arithmeticAction_1 γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖number_field_evaluation_estimate M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖number_field_evaluation_estimate M τ‖ ^ (2 * k)) := by ring
  have commutator_of_weight_vector := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact commutator_of_weight_vector

private theorem norm_evaluation_le (h_loc_8626 : extension_polynomial_relation_hypothesis) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ exi_130 g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖number_field_evaluation_estimate M τ‖ ≤ B := by
  choose C hC using fun i : FiniteRelationWitnesses g M => h_loc_8626 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem invariant_period_of_is_form (hL2 : nondegenerate_matrix_conditions) (h_loc_2888 : LieComparisonWitness) (hA2 : binary_lie_comparison_property) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} {k : ℕ} {f : WittCoordinateLift g → ℂ} (hΓ : Over Γ M) (hf : IsForm_1 Γ k f) :
    InvariantPeriodFunction M (2 * scaled_witness_card_factorial g M * k) fun τ => f τ ^ scaled_witness_card_factorial g M := by
  obtain ⟨C, hC⟩ := exists_modular_form_bound hL2 h_loc_2888 hA2 hl hΓ hf
  obtain ⟨-, -, -, h_loc_21932, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ scaled_witness_card_factorial g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact h_loc_21932 τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have hlo_102 := evaluation_scalar_power_identity hB γ hτ (h_loc_21932 τ hτ) hs
    show f (arithmeticAction_1 γ.1 τ) ^ scaled_witness_card_factorial g M = s ^ (2 * scaled_witness_card_factorial g M * k) * f τ ^ scaled_witness_card_factorial g M
    rw [pow_mul s (2 * _) k, hlo_102]
    rcases modular_form_transform_estimate hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(polynomial_complexity_even g M).neg_pow]; ring
  · calc ‖f τ ^ scaled_witness_card_factorial g M‖ = ‖f τ‖ ^ scaled_witness_card_factorial g M := norm_pow _ _
      _ ≤ (|C| * ‖number_field_evaluation_estimate M τ‖ ^ (2 * k)) ^ scaled_witness_card_factorial g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ scaled_witness_card_factorial g M * ‖number_field_evaluation_estimate M τ‖ ^ (2 * scaled_witness_card_factorial g M * k) := by ring

private theorem is_form_of_homogeneous (hL2 : nondegenerate_matrix_conditions) (hA2 : binary_lie_comparison_property) (h_loc_8626 : extension_polynomial_relation_hypothesis) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) (k : ℕ) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ) (hP : P.IsHomogeneous k) :
    IsForm_1 (trace_span_of_paired_scalars g M) (scaled_witness_card_factorial g M * k) fun τ => eval (number_field_evaluation_estimate M τ) P ^ (2 * scaled_witness_card_factorial g M) := by
  obtain ⟨hstab, -, -, h_loc_21932, -, -, hnorm, complex_function_pairing⟩ := hA2 g M 𝒯 hl
  have hu := complex_function_pairing k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.integral_of_derivation_valuation_bounds.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have hlo_102 := evaluation_scalar_power_identity hB γ hτ (h_loc_21932 τ hτ) hs
    have hinv := hu.inv τ hτ (arithmeticAction_1 γ.1 τ) (matrix_action_mem_of_maps_le hL2 γ hτ) s hs
    show eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) P ^ (2 * scaled_witness_card_factorial g M) =
      (den γ.1 τ).det ^ (scaled_witness_card_factorial g M * k) * eval (number_field_evaluation_estimate M τ) P ^ (2 * scaled_witness_card_factorial g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, hlo_102]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, h_le_2249⟩ := norm_evaluation_le h_loc_8626 M hc
    refine ⟨|C₀| ^ (2 * scaled_witness_card_factorial g M) * B ^ (2 * scaled_witness_card_factorial g M * k), fun τ hτ hpos => ?_⟩
    have hX := matrix_action_mem_of_maps_le hL2 γ hτ
    calc ‖eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) P ^ (2 * scaled_witness_card_factorial g M)‖
        = ‖eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) P‖ ^ (2 * scaled_witness_card_factorial g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ k) ^ (2 * scaled_witness_card_factorial g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * scaled_witness_card_factorial g M) * (‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 2) ^ (scaled_witness_card_factorial g M * k) := by ring
      _ = |C₀| ^ (2 * scaled_witness_card_factorial g M) * (‖(den γ.1 τ).det‖ * ‖number_field_evaluation_estimate M τ‖ ^ 2) ^ (scaled_witness_card_factorial g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * scaled_witness_card_factorial g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (scaled_witness_card_factorial g M * k) := by
          gcongr; exact h_le_2249 τ hτ hpos
      _ = |C₀| ^ (2 * scaled_witness_card_factorial g M) * B ^ (2 * scaled_witness_card_factorial g M * k) * ‖(den γ.1 τ).det‖ ^ (scaled_witness_card_factorial g M * k) := by
          ring

end SiegelGeometry.DifferentialMatrices

open SiegelGeometry.DifferentialMatrices in
theorem SiegelGeometry.DifferentialMatrices.polynomial_bound_of_nondegenerate : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.LieComparisonWitness → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.extension_polynomial_relation_hypothesis → SiegelGeometry.polynomial_degree_condition_73 := by
  intro hL2 h_loc_2888 hA2 h_loc_8626 g M 𝒯 hl
  exact ⟨scaled_witness_card_factorial g M, polynomial_complexity_pos hl.1, fun Γ k f hΓ hf => invariant_period_of_is_form hL2 h_loc_2888 hA2 hl hΓ hf,
    fun k P hP => is_form_of_homogeneous hL2 hA2 h_loc_8626 hl k P hP⟩
