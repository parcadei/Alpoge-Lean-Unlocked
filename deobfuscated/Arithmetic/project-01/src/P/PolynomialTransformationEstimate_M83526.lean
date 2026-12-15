module

public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Matrix

theorem polynomial_transformation_estimate : root_translation_polynomial_degree_condition := by
  intro blo_104 hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 h_arg_11444 φ μ μ' u v f W F δ h_arg_4253 ϖ δ' h_loc_19683 β γ hr hc hδ hF prime_measure_eq_3 h_irred
  set w := φ.map_additive_coeffs (𝒟.base W) ^ p with hw
  let Φ : h_arg_11444.filtered_piece_le_homogeneous_image →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.specialization_at_marked_point (RingHom.id R') ω = Φ ω := fun _ => rfl
  have com_102 : ∀ ω, μ.specialization_at_marked_point φ.map_additive_coeffs ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [ApproximateRootTranslations.TranslationTestFamily.specialization_at_marked_point, hc.2, Φ]
  have hdiff : ∀ j, μ.specialization_at_marked_point φ.map_additive_coeffs (𝒟.translation_linear_map (μ.func j)) =
      (v * u) • μ'.specialization_at_marked_point (RingHom.id R') (h_arg_11444.translation_linear_map (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.map_preserves_ratio_space (μ.func j).2⟩ : h_arg_11444.exists_polynomial_of_independent_ratios n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [com_102, φ.map_translation_linear_map, hz, map_smul, map_smul, hΦ, smul_smul]
  have h_mem_1416 : ∀ b, w * δ' b = φ.map_additive_coeffs (F.scaled_derivation_value_1 p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.map_additive_coeffs (F.scaled_derivation_value p 𝒟.base i b) := fun b => by
    simpa using (blo_104 p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.map_additive_coeffs 1 δ' prime_measure_eq_3 b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 h_arg_11444 φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.scaled_derivation_value_1 p 𝒟.base δ) (F.scaled_derivation_value p 𝒟.base))
    (fun i => i.elim h_arg_4253 ϖ) 1 δ' h_loc_19683 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) h_irred (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_mem_1416 b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (h_arg_4253 a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.specialization_at_marked_point (RingHom.id R') (h_loc_19683 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.specialization_at_marked_point (RingHom.id R') (h_arg_11444.translation_linear_map z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (h_loc_19683 c) = U a + Φ (h_arg_11444.translation_linear_map z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.map_additive_coeffs (fun i => δ' (f i)) (μ.polynomial β γ h_arg_4253 ϖ) =
      v ^ g * (v * u) ^ r * μ'.principal_minor_matrix (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.specialization_at_marked_point φ.map_additive_coeffs (h_arg_4253 a) + ∑ s, δ' (f s) • μ.specialization_at_marked_point φ.map_additive_coeffs (ϖ s a))
        (fun b => μ.specialization_at_marked_point φ.map_additive_coeffs (𝒟.translation_linear_map (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.specialization_at_marked_point (RingHom.id R') (h_arg_11444.translation_linear_map (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, com_102, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix_substitution, ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix]
  have dif_105 : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' h_arg_11444 μ' (RingHom.id R') β γ U _ hr hmem, hL, dif_105, hw,
    ← pow_mul]
  ring

end w_arith.AbelianHeights_1.valuation_level_condition
