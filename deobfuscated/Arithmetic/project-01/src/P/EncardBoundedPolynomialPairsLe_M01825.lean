import P.ExistsDerivationTestFamily_M49330

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 MvPolynomial EquivariantAnalyticCover

variable {K : Equ_100} {e : Alg_100 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : EquivariantAnalyticCover g q m C (bou_100 (e '' K))} {Y' : EquivariantAnalyticCover g q m' C' (bou_100 (e '' K))} {c : The_100 g k m}
  {c' : The_100 g k m'}

private theorem exists_separating_vector_over_base {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((finite_place_sum.K.obs_100.annihilator_condition_iff φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_row_indicator {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem extension_degree_bound_ne_zero_1 (k₀ : k ≠ 0) : extension_degree_bound g k ≠ 0 := by
  unfold extension_degree_bound polynomial_level_bound
  positivity

private theorem valuation_specialization_of_injective {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : FiniteRelationWitnesses (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), AdjointGeneratingTriple.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem scaled_adjoint_embedding (l : coordinate_index_type_1 g k) :
    period_coordinate_vector_1 l = ((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up l) := by
  rw [period_coordinate_vector_1, torsion_card_le_degree_pow, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem cover_map_eq_of_dvd (k₀ : k ≠ 0) (l : coordinate_index_type_1 g k) : ∃ l' : coordinate_index_type_1 g k,
    (∃ t, AdjointGeneratingTriple.up l' = 2 • (AdjointGeneratingTriple.up l + (8 * k * extension_degree_bound g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : EquivariantAnalyticCover g q m C Γ), q ∣ k → Y.cover.map (period_coordinate_vector_1 l') = Y.cover.map (2 • period_coordinate_vector_1 l) := by
  obtain ⟨l', t, h⟩ := valuation_specialization_of_injective (s := 16 * k * extension_degree_bound g k)
    (by have := extension_degree_bound_ne_zero_1 (g := g) k₀; positivity) (2 • AdjointGeneratingTriple.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [scaled_lattice_embedding_bound k₀ hq h, scaled_adjoint_embedding, two_smul, two_smul, AdjointGeneratingTriple.weierstrass_p_add, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem EquivariantAnalyticCover.ComplexPeriodMap.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.ComplexPeriodMap Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem EquivariantAnalyticCover.ComplexPeriodMap.local_data_add_nsmul {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.ComplexPeriodMap Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def encard_bounded_polynomial_pairs_le (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k) :=
  {p | (16 * extension_degree_bound g k) • Y.cover.map (period_coordinate_vector_1 p.1) = 0 ∧
    Y'.cover.map (U (period_coordinate_vector_1 p.1)) = Y'.cover.map (period_coordinate_vector_1 p.2)}

private theorem bounded_pairs_encard_symm (h : Y.ComplexPeriodMap Y' U) (h' : Y'.ComplexPeriodMap Y U.symm) :
    Prod.swap ⁻¹' encard_bounded_polynomial_pairs_le Y Y' k U = encard_bounded_polynomial_pairs_le Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.local_data_add_nsmul hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.local_data_add_nsmul hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem graded_pair_of_lattice_comparison (v : c.theta_value_entry_nonvanishing K n) (dvd : q ∣ k) (t : Y.theta_table_compatible e c) (t' : Y'.theta_table_compatible e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.ComplexPeriodMap Y' U) (filtered_piece_le_homogeneous_image : ∃ G, Y.paired_label_condition Y' d (Y.lattice_product_comparison Y' U) G) :
    c.graded_pair_condition c' q d (encard_bounded_polynomial_pairs_le Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := extension_degree_bound_ne_zero_1 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * extension_degree_bound g k) • Y.cover.map (period_coordinate_vector_1 l) = 0 := by
      rw [← map_nsmul, scaled_adjoint_embedding, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show exists_kernel_vector_or_bounded_multiplier (q • x) = q • exists_kernel_vector_or_bounded_multiplier x from map_nsmul (period_lattice_hom g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := exists_period_coordinate_lift k₀ dvd (h.local_data_add_nsmul z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := filtered_piece_le_homogeneous_image
  choose w hw using fun i => closed_coefficients_in_tower (hG i)
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  have origin : ∀ i, Y.exists_derivation_test_family 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.exists_derivation_test_family, scaled_adjoint_embedding, show AdjointGeneratingTriple.up (0 : coordinate_index_type_1 g k) = 0 from rfl,
      AdjointGeneratingTriple.lattice_embedding_zero, smul_zero]
  obtain ⟨y, hy, y₀⟩ := exists_separating_vector_over_base e (fun z : _ × Fin m' × Fin m' => z.1 ∈ encard_bounded_polynomial_pairs_le Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (period_coordinate_vector_1 p.1) (period_coordinate_vector_1 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.exists_derivation_test_family, t'.exists_derivation_test_family] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_row_indicator _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_row_indicator _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_row_indicator _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.exists_derivation_test_family 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [sum_row_indicator _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_row_indicator _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_row_indicator _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem prescribed_factors_of_cover_eq (t : Y.theta_table_compatible e c) {s : RingAut Alg_100} {σ : Eff_100.bou_100 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : coordinate_index_type_1 g k}
    (h : Y.action σ (Y.cover.map (period_coordinate_vector_1 l)) = Y.cover.map (period_coordinate_vector_1 l')) : c.PrescribedLocalFactors s l l' := by
  obtain ⟨a, ha⟩ := exists_scalar_galois_coordinates.1 h
  simp only [t.exists_derivation_test_family, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem The_100.exists_paired_label_family (v : c.theta_value_entry_nonvanishing K n) (v' : c'.theta_value_entry_nonvanishing K n') (dvd : q ∣ k) (t : Y.theta_table_compatible e c)
    (t' : Y'.theta_table_compatible e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.ComplexPeriodMap Y' U) (h' : Y'.ComplexPeriodMap Y U.symm)
    (filtered_piece_le_homogeneous_image : ∃ G, Y.paired_label_condition Y' d (Y.lattice_product_comparison Y' U) G) (h_loc_12718 : ∃ G, Y'.paired_label_condition Y d (Y'.lattice_product_comparison Y U.symm) G) :
    c.ValuationExtensionAxioms c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := extension_degree_bound_ne_zero_1 (g := g) k₀
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  refine ⟨encard_bounded_polynomial_pairs_le Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, graded_pair_of_lattice_comparison v dvd t t' h filtered_piece_le_homogeneous_image, ?_⟩
  · have z : period_coordinate_vector_1 (0 : coordinate_index_type_1 g k) = 0 := by
      rw [scaled_adjoint_embedding, show AdjointGeneratingTriple.up (0 : coordinate_index_type_1 g k) = 0 from rfl, AdjointGeneratingTriple.lattice_embedding_zero, smul_zero]
    simp [encard_bounded_polynomial_pairs_le, z]
  · obtain ⟨l, h₁, h₂⟩ := cover_map_eq_of_dvd (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := cover_map_eq_of_dvd (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := DualLieFrames.T.exists_complex_aut_extension e s.1
    let τ : Eff_100.bou_100 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * extension_degree_bound g k) • Y.action τ (Y.cover.map (period_coordinate_vector_1 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := exists_period_coordinate_lift k₀ dvd z
    obtain ⟨l', hl'⟩ := exists_period_coordinate_lift k₀ dvd (h.local_data_add_nsmul (hl ▸ z))
    have act := h.action τ (16 * extension_degree_bound g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, prescribed_factors_of_cover_eq t hσ hl.symm,
      prescribed_factors_of_cover_eq t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [bounded_pairs_encard_symm h h']
    exact graded_pair_of_lattice_comparison v' dvd t' t h' h_loc_12718

end NumberFieldEmbeddings_1
