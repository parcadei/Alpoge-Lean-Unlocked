module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

namespace w_arith.AbelianHeights_1.RelativeForm_1
open _root_.w_arith.AbelianHeights_1.Neron_1 _root_.w_arith.AbelianHeights_1.Dual _root_.w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Module

namespace IndependentDifferentials

theorem finrank_differentials_of_dual_tangents {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : intermediate_valuation_restriction) {T : Fin g → F} (hT : Dua_100 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, transcendence_basis_scaled_option⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := transcendence_basis_scaled_option hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [gram_form_eq_quadratic_of_sum, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli commuting_matrix_polynomial_relation), Fintype.card_fin]

end IndependentDifferentials

public theorem dedekind_bound_of_witt_homogeneity :
    WittHomogeneityHypotheses → orbit_label_condition → polynomial_relation_condition_1 → dedekind_domain_condition_2 → dedekind_extension_condition_10 → matrix_bound_dedekind_number_field_condition := by
  intro k hI hD int_109 hL c hc K _ A S hS m hm H hH
  have complex_function_pairing : m.base_change_volume_form K A.coordinate_field_of_two_families =
      gram_form_eq_quadratic_of_sum K (m.coeff : A.coordinate_field_of_two_families) fun j => (m.coord j : _) := rfl
  have hx := ((k.dual_additive_lattice_condition K A.coordinate_field_of_two_families A.dim).1 m).1
  have hrank : finrank A.coordinate_field_of_two_families Ω[A.coordinate_field_of_two_families⁄K] = A.dim :=
    IndependentDifferentials.finrank_differentials_of_dual_tangents k.dual_intermediate_valuation_restriction hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : model_height_condition m (smoothMultipliers_1 K (𝓞 K) (m.base_change_volume_form K A.coordinate_field_of_two_families)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.exists_scalar_transform_of_homogeneous K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, nonvanishing_on_closed_ball_of_frequently, hcov, hB⟩ := int_109 K A m hm h0
    refine hL K A.coordinate_field_of_two_families base_field (algebraMap K base_field) ψ nonvanishing_on_closed_ball_of_frequently A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, exh_100⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, nonvanishing_on_closed_ball_of_frequently, hcov, trace_bound_of_entry_bounds⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.coordinate_field_of_two_families) _ F ψ s nonvanishing_on_closed_ball_of_frequently hx trace_bound_of_entry_bounds
  have h_le_6417 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ nonvanishing_on_closed_ball_of_frequently A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero h_le_6417 (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [complex_function_pairing, Function.comp_def] using hdesc s c (complex_function_pairing ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h_le_6417
  have ha := (le_max_left _ _).trans exh_100
  have hb := (le_max_right _ _).trans exh_100
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end w_arith.AbelianHeights_1.RelativeForm_1
