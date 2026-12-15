import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



open CategoryTheory AlgebraicGeometry Module

theorem auxiliary_size_bounds_mono {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : AuxiliarySizeBounds b m s z) (hb : b ⊆ b') : AuxiliarySizeBounds b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem bounded_triple_mono {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : bounded_triple τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : bounded_triple τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem projection_comp_differential_model {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E)
    (w : φ.C.X) : Φ.π (φ.i w) = combine_projector_height_bounds φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem bivariate_height_nonneg_6 {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ bivariate_height_1 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem arithmetic_geometry_height_condition : boundedness_hypothesis_1 := by
  classical
  intro _ hU hV submodule_independence hR h_loc_4065 special_linear hA h_mem_2241 h_loc_8050 h_loc_13446 h_mem_2304 h_arg_5602 Φ ν ν' s r k n hgen hfm hpres
  have h_loc_20504 : kernel_continuity_condition Φ.c := fun y => (special_linear Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, is_unit_at z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ localRing_1 z :=
    h_loc_13446 Φ.X ν ν' Φ.c s r k h_loc_20504 hpres
  choose O j h_mem_1530 hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, h_ne_176, h_integrable_60⟩ := h_loc_8050 Φ.X Φ.T Φ.π Φ.c O h_loc_20504 hgen h_mem_1530
  choose h_mem_566 hWV h_loc_11180 h_arg_12234 h_arg_6515 using h_integrable_60
  choose y hy using h_mem_566
  obtain ⟨prime_measure_cutoff, P, h_ne_181⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin prime_measure_cutoff), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).period_generator_1).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).period_generator_1,
        IsRegularOn_1 ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨h_mem_1579, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := h_arg_12234 i w hwV
        have hu := (P l).unit w h_mem_1579
        have hc := (special_linear Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w h_mem_1579).1
  obtain ⟨N₀, hN₀⟩ := submodule_independence Φ (Fin ν₁) (Fin prime_measure_cutoff) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).period_generator_1) h_ne_176 h_ne_181
    (fun i => ⟨hWV i, h_loc_11180 i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (h_arg_6515 i w hw)⟩) hS'
  have hpat := fun l => h_arg_5602 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b h_loc_20923 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, complex_function_pairing, h_loc_2874⟩ := h_mem_2241 Φ E φ x
  obtain ⟨l₁, hl₁, local_valuation_transfer_of_variable_family⟩ := h_mem_2304 Φ.X ν ν' Φ.c s r k h_loc_20504 hpres E (x.1 ≫ φ.i) a b m ha hb
  have int_109 := fun l => hpat l E φ τ κ z G complex_function_pairing h_loc_20923
  choose lie_functional_bound h_loc_16683 h_arg_12239 h_arg_3579 using int_109
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : φ.C.X, Φ.π (φ.i w) = combine_projector_height_bounds φ.t := projection_comp_differential_model φ
  have hq : combine_projector_height_bounds φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : combine_projector_height_bounds (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have h_ne_5 : ∀ i, combine_projector_height_bounds (x.1 ≫ φ.i) ∈ W i → combine_projector_height_bounds φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (combine_projector_height_bounds (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, exists_ad_nilpotent_eigenvector_of_row_pairings] at h1
  obtain ⟨⟨h_arg_14658, h_loc_9, h_arg_13502⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨psi_lift_eq_phi, h_loc_5539, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have com_102 : ∀ i, combine_projector_height_bounds (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      has_rational_function_value φ.q (η i / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' ∧
      has_rational_function_value (x.1 ≫ φ.i) (η i / Φ.c (combine_projector_height_bounds (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := h_arg_6515 i _ hi
    have hreg : η i / Φ.c (combine_projector_height_bounds φ.q) ^ m ∈ localRing_1 (combine_projector_height_bounds φ.q) := by
      rw [hq]
      exact h_arg_12234 i _ (by rw [exists_ad_nilpotent_eigenvector_of_row_pairings]; exact h_ne_5 i hi)
    exact ⟨psi_lift_eq_phi ⟨_, hreg⟩, h_arg_14658 ⟨_, hu.2.1⟩, (h_loc_5539 _ _).2 ⟨hreg, rfl⟩, (h_loc_9 _ _).2 ⟨hu.2.1, rfl⟩,
      (h_arg_13502 _).2 hu⟩
  choose η' α complex_coordinates hα hα0 using com_102
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // combine_projector_height_bounds (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion lie_functional_bound, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact h_loc_2874 ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => h_arg_12234 i _ (by rw [exists_ad_nilpotent_eigenvector_of_row_pairings]; exact h_ne_5 i hi)) (complex_coordinates i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => h_loc_16683 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ bivariate_height_1 G + (finrank ℚ E : ℝ) := by
      have := bivariate_height_nonneg_6 G
      positivity
    refine bounded_triple_mono (h_arg_12239 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, h_le_6888⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', h_arg_8997, h_arg_7947⟩ := h_le_6888 _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ h_arg_8997, ?_⟩
      have hlt_103 : η i ≠ 0 := fun h => (h_arg_6515 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := local_valuation_transfer_of_variable_family (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) h_arg_7947 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (generic_point_morphism _), (h_loc_4065 E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, noe_100⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, h_loc_10036, h_loc_15316⟩ := h_arg_3579 l β' (η i) (η' i hi) hβ' noe_100 (complex_coordinates i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h_loc_10036⟩,
        auxiliary_size_bounds_mono h_loc_15316 ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
