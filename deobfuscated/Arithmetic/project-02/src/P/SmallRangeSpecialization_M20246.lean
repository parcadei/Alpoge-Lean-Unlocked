import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace exists_finite_auxiliary_size_witnesses
open CategoryTheory AlgebraicGeometry

theorem value_unique (lie_bracket_space_2 : ded_100) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : has_rational_function_value p f z) (h' : has_rational_function_value p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := lie_bracket_space_2 X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem coordinate_transcendental (hG : ValuationChainHypotheses) {E : Type} [Field E] [NumberField E] (C : SmoothCurve_1 E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem affine_open_ring_finite_type {Φ : SchemeFamilyOverRationals} (P : Φ.FinitePadicDifferentialData) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.is_affine_open⟩
    ⟨P.U, P.affine⟩ P.le

theorem small_range_specialization {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end exists_finite_auxiliary_size_witnesses

theorem arithmetic_geometry_condition_1 : bounded_comparison_condition := by
  intro hG hCD h_le_5751 hL h_subset_62 h_loc_17862 special_linear hne_107 h_le_7064 h_mem_1663 Φ P n m N h_le_5627
  classical
  have exists_weighted_homogeneous_monic_relation : ∀ l, ∃ growth_ideal, boundary_control P.A (P.u l) (P.δ (P.u l)) growth_ideal :=
    fun l => hCD P.A P.B P.δ P.delta_condition (P.u l)
  choose Non_101 h_loc_1758 using exists_weighted_homogeneous_monic_relation
  have h_loc_7943 : ∀ a : P.g, linear_forms_subspace_condition P.B (a : P.A) := fun a => h_mem_1663 Φ P.toFinitePadicDifferentialData a h_le_5627 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have h_loc_19600 := fun (l : Fin P.n) (a : P.g) => h_le_5751 P.A P.B a a (P.u l) (P.δ (P.u l)) (Non_101 l) n
    (exists_finite_auxiliary_size_witnesses.affine_open_ring_finite_type P.toFinitePadicDifferentialData) (h_loc_1758 l) (h_loc_7943 a)
  choose ch hch using h_loc_19600
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, Non_101 l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G complex_function_pairing h_loc_20923
  by_cases hU : combine_projector_height_bounds φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (hne_107 Φ E φ P.toFinitePadicDifferentialData).1 hU
  obtain ⟨hgen, -⟩ := (hne_107 Φ E φ P.toFinitePadicDifferentialData).2 t ρ hres
  obtain ⟨⟨ψ, hψ, h_integrable_36⟩, -⟩ := h_subset_62 Φ.X φ.C.field φ.q
  have hc : Φ.c (combine_projector_height_bounds φ.q) ≠ 0 := (special_linear Φ _).1
  have h_loc_5603 : is_unit_at (combine_projector_height_bounds φ.q) (P.e / Φ.c (combine_projector_height_bounds φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (combine_projector_height_bounds φ.q), h_loc_5603.2.1⟩ with h_arg_3884
  have hε : ε ≠ 0 := (h_integrable_36 _).2 h_loc_5603
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact complex_function_pairing.1 (zero_smul _ _)
  have wed_100 : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := wed_100 (P.δ (P.u l))
    have h_le_7000 : Φ.ApproximateInvariantBounds (Φ.c (combine_projector_height_bounds φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (combine_projector_height_bounds φ.q))) := by
      unfold SchemeFamilyOverRationals.ApproximateInvariantBounds
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have com_102 : has_rational_function_value φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (combine_projector_height_bounds φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 h_loc_5603.2.1, by
        rw [show (⟨_, mul_mem h1 h_loc_5603.2.1⟩ : localRing_1 (combine_projector_height_bounds φ.q)) =
          ⟨_, h1⟩ * ⟨_, h_loc_5603.2.1⟩ from rfl, map_mul, e1]⟩
    rw [complex_function_pairing.2 _ _ _ _ h_le_7000 (hres.2.2 _) com_102, smul_smul]
  have trace_bound_of_entry_bounds := exists_finite_auxiliary_size_witnesses.coordinate_transcendental hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, global_bound_of_local_estimates⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, global_bound_of_local_estimates, ?_⟩
    · refine ((h_loc_1758 l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := Non_101) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G trace_bound_of_entry_bounds hgen hd global_bound_of_local_estimates h_loc_20923).trans ?_
      have h0 : (0 : ℝ) ≤ bivariate_height_1 G + Module.finrank ℚ E := by
        unfold bivariate_height_1
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb complex_coordinates
    obtain ⟨w, h_loc_21954, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have noe_100 : ∀ b, P.ι b ∈ P.period_generator_1 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [exists_finite_auxiliary_size_witnesses.value_unique h_subset_62 (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 complex_coordinates
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact h_loc_5603.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (combine_projector_height_bounds φ.q))⁻¹, h_loc_5603.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [h_arg_3884, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h_loc_5603.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : localRing_1 (combine_projector_height_bounds φ.q)) =
          ⟨η / Φ.c (combine_projector_height_bounds φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (combine_projector_height_bounds φ.q))⁻¹, h_loc_5603.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (combine_projector_height_bounds φ.q) ^ m * ((P.e / Φ.c (combine_projector_height_bounds φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨h_arg_9225, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ h_arg_9225).1 (h_le_7064 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((h_loc_17862 Φ.T P.V E).1 φ.t).1 h_arg_9225
    have global_bound_of_local_estimates : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have h_subset_79 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with h_arg_11472
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← h_subset_79, P.eq' a ha, map_sum]
      simp only [map_mul, h_arg_11472]
    have finite_family_of_valuation_bound : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, h_arg_11472]
    have eva_108 : e ≠ 0 := by
      intro h0
      apply global_bound_of_local_estimates
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, h_le_2620, hl⟩ := (hM' φ.C.field β e hβ).2 eva_108
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h_le_2620, global_bound_of_local_estimates⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (noe_100 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => noe_100 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) h_loc_21954
      rw [← finite_family_of_valuation_bound, hwe] at key
      convert key using 1
      exact exists_finite_auxiliary_size_witnesses.small_range_specialization _ _ _ _ _ _ h_le_2620 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => noe_100 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) h_loc_21954
      rw [← hsa, hwe] at key
      convert key using 1
      exact exists_finite_auxiliary_size_witnesses.small_range_specialization _ _ _ _ _ _ h_le_2620 hε hκ

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
