import P.ExistsDerivationTestFamily_M49330

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 MvPolynomial EquivariantAnalyticCover

variable {K : Equ_100} {e : Alg_100 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : EquivariantAnalyticCover g q m C (bou_100 (e '' K))} {Y' : EquivariantAnalyticCover g q m' C' (bou_100 (e '' K))} {c : The_100 g k m}
  {c' : The_100 g k m'}

theorem The_100.DoublingStablePairs.symm {S} (h : c.DoublingStablePairs c' K q d S) : c'.DoublingStablePairs c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, der_100, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := der_100 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem scaled_adjoint_embedding (l : coordinate_index_type_1 g k) :
    period_coordinate_vector_1 l = ((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up l) := by
  rw [period_coordinate_vector_1, torsion_card_le_degree_pow, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem period_vector_zero_of_up_zero {l : coordinate_index_type_1 g k} (h : AdjointGeneratingTriple.up l = 0) : period_coordinate_vector_1 l = 0 := by
  rw [scaled_adjoint_embedding, h, AdjointGeneratingTriple.lattice_embedding_zero, smul_zero]

private theorem cover_period_vector_double (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : coordinate_index_type_1 g k}
    (h : ∃ t, AdjointGeneratingTriple.up l' = 2 • (AdjointGeneratingTriple.up l + (8 * k * extension_degree_bound g k) • t)) :
    Y.cover.map (period_coordinate_vector_1 l') = 2 • Y.cover.map (period_coordinate_vector_1 l) := by
  obtain ⟨t, h⟩ := h
  rw [scaled_lattice_embedding_bound k₀ hq (x := 2 • AdjointGeneratingTriple.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    scaled_adjoint_embedding, smul_comm 2, show exists_kernel_vector_or_bounded_multiplier (2 • AdjointGeneratingTriple.up l) = 2 • exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up l) from map_nsmul (period_lattice_hom g) 2 _]

private theorem action_cover_period_vector (t : Y.theta_table_compatible e c) {σ : Eff_100.bou_100 (e '' K)} {s : RingAut Alg_100}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : coordinate_index_type_1 g k} (h : c.PrescribedLocalFactors s l l') :
    Y.action σ (Y.cover.map (period_coordinate_vector_1 l)) = Y.cover.map (period_coordinate_vector_1 l') :=
  exists_scalar_galois_coordinates.2 ((proportional_iff_cross_mul (derivation_test_ne_zero _)).2 fun i j => by
    simp only [t.exists_derivation_test_family, hs, ← map_mul, h i j])

private theorem dense_of_divisible_period_points {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : coordinate_index_type_1 g k, (∃ t, AdjointGeneratingTriple.up l = q • t) → Y.cover.map (period_coordinate_vector_1 l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : extension_degree_bound g k = q * (16 * q * R.factorial * (u * polynomial_level_bound g (16 * k))) := by
    rw [extension_degree_bound]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (Wei_100.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.invariant_spanning_family_criterion.isTheta i).weighted_frame_of_homogeneous_eval) hQ).exists_nonzero_torsion_evaluation Y.cover.exi_130 (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := 16 * k * extension_degree_bound g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : AdjointGeneratingTriple.up b = q • l + (16 * k * extension_degree_bound g k) • (-l') := by
    rw [zero_add b, show AdjointGeneratingTriple.up (0 : coordinate_index_type_1 g k) = 0 by ext <;> simp [AdjointGeneratingTriple.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (scaled_lattice_embedding_bound (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v wed_100 => ⟨l + (16 * v * extension_degree_bound g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [wed_100]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [exists_derivation_test_family, show exists_kernel_vector_or_bounded_multiplier (q • l) = q • exists_kernel_vector_or_bounded_multiplier l from map_nsmul (period_lattice_hom g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, torsion_card_le_degree_pow, hM]
  congr 2
  push_cast
  field_simp

theorem The_100.DoublingStablePairs.cover_map_prod {S} (h : c.DoublingStablePairs c' K q d S) (v : c.theta_value_entry_nonvanishing K n)
    (dvd : q * q * (number_field_degree_bound_2 g q d).factorial ∣ k) (t : Y.theta_table_compatible e c) (t' : Y'.theta_table_compatible e c') :
    Y.AnalyticSolutionChart Y' d ((fun p => (Y.cover.map (period_coordinate_vector_1 p.1), Y'.cover.map (period_coordinate_vector_1 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, der_100, ⟨eq_zero_of_grid_vanishing, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [period_vector_zero_of_up_zero, z₁, z₂]⟩, ?_, fun σ => ?_, dense_of_divisible_period_points v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (cover_period_vector_double v.ne_zero hq u) (cover_period_vector_double v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := DualLieFrames.T.exists_compatible_action_of_fixes e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := der_100 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_cover_period_vector t hs u).symm (action_cover_period_vector t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := eq_zero_of_grid_vanishing l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => exists_homogeneous_polynomial_sum fun μ => e (G i μ)
  have table (l i) : eval (Y.exists_derivation_test_family (period_coordinate_vector_1 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.exists_derivation_test_family, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← period_vector_zero_of_up_zero z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (proportional_iff_cross_mul (x := fun i => eval (Y.exists_derivation_test_family (period_coordinate_vector_1 p.1)) (Q i))
    (Y'.derivation_test_ne_zero (period_coordinate_vector_1 p.2))).2 fun i j => by
      simp only [table, t'.exists_derivation_test_family, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.exists_derivation_test_family a = _ from _root_.funext hκ, eval_binary_form_smul (hQ i), hu, hκ']
  ring

end NumberFieldEmbeddings_1
