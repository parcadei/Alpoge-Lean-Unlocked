import P.AnalyticLocalSection_M94713
set_option autoImplicit false

open MvPolynomial ProjectiveVarieties_1 SmoothHypersurfaces_1

theorem ProjectiveVarieties_1.ideal_submodule_of_projective_polynomial : ProjectiveVarieties_1.analytic_polynomial_condition_14 → ProjectiveVarieties_1.polynomial_system_jacobian_and_base_change → ProjectiveVarieties_1.projective_polynomial_condition → ProjectiveVarieties_1.projective_family_bounds_and_ideal_recovery := by
  intro hSB h_le_2615 h_loc_10555 N n d a b K J _ _ _ I G hM h_loc_21568 hG
  obtain ⟨h1, h2, -, -, h5, abv_100, -⟩ := hSB N K (ProjectiveVarieties_1.gen G)
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, -, -, -⟩ := h_le_2615 N K J G
  have hgen : ProjectiveVarieties_1.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have h_exists_135 : ProjectiveVarieties_1.exists_nsmul_mem_lattice_span (ProjectiveVarieties_1.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, h_arg_2280, h_arg_7853⟩ := hM.integral K (RingHom.id K)
  have h_loc_9710 : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : ProjectiveVarieties_1.is_polynomial_map N K →+* ProjectiveVarieties_1.is_polynomial_map N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have h_loc_18635 : ProjectiveVarieties_1.exists_nsmul_mem_lattice_span I = I := by rw [← h_exists_135]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (h_arg_2280 f).2 (by rw [h_loc_9710]; exact fun _ => ⟨0, by simpa using hf⟩)
  have h_mem_2304 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (h_arg_2280 f).1 hf
    rw [h_loc_9710] at h
    rw [← h_loc_18635]
    exact h
  have h_le_8345 : ∀ l, (X l : ProjectiveVarieties_1.is_polynomial_map N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (h_arg_7853 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have combine_polynomial_atlases : ProjectiveVarieties_1.ExponentialIntegrabilityBounds n a b e (ProjectiveVarieties_1.gen G) γ := (abv_100 n a b e γ).1 (by rw [h_exists_135]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), ProjectiveVarieties_1.power_series_evaluation_condition (ProjectiveVarieties_1.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, ProjectiveVarieties_1.IntegralDifferentialBasis (ProjectiveVarieties_1.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := combine_polynomial_atlases.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have eval2_smul_of_is_homogeneous : ProjectiveVarieties_1.polynomial_map_family_bound (N - (n + 1)) G := by
    refine h_loc_10555 N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((exists_ad_nilpotent_eigenvector_of_row_pairings k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (row_100 G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((exists_ad_nilpotent_eigenvector_of_row_pairings k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * row_100 G ι κ) ^ f ∈ I := by rw [← h_exists_135]; exact h1 hf
      have hm : row_100 G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (h_le_8345 l)
      have h_ne_zero_553 : row_100 G ι κ ∈ ProjectiveVarieties_1.exists_nsmul_mem_lattice_span (ProjectiveVarieties_1.gen G) := by rw [h_exists_135]; exact h_mem_2304 _ hm
      exact h_ne_zero_553 l
  have commuting_matrix_polynomial_relation : ProjectiveVarieties_1.polynomial_direction_condition_1 (ProjectiveVarieties_1.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, h_arg_993, h_arg_5148⟩ := hM.integral k φ
    have h_loc_10616 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (h_arg_993 p).2 fun _ => ⟨0, by simpa using hp⟩
    have h_loc_1568 : (∑ i, C (l i) * X i : ProjectiveVarieties_1.is_polynomial_map N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : ProjectiveVarieties_1.power_series_evaluation_condition (ProjectiveVarieties_1.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← h_exists_135]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := h_loc_1568
    have h_lt_325 : (∑ i, C (l i) * X i : ProjectiveVarieties_1.is_polynomial_map N k) = 0 := h_arg_5148 _ (hQp.mem_of_pow_mem m (h_loc_10616 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) h_lt_325
    simpa [Pi.single_apply] using this
  refine ⟨?_, h_exists_135⟩
  unfold ProjectiveVarieties_1.polynomial_map_family_bounds ProjectiveVarieties_1.polynomial_family_bounds
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, eval2_smul_of_is_homogeneous, e, γ, combine_polynomial_atlases⟩, commuting_matrix_polynomial_relation,
    by rw [h_exists_135]; exact h_loc_21568, fun f hf hd => (hG f).2 ⟨by rw [← h_exists_135]; exact hf, hd⟩⟩
