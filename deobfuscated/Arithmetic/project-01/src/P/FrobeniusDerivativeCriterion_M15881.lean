import P.DetImaginaryPartTransform_M27896
import P.LinearIndependentOfLocalMatrix_M68135
import P.ComputablePredLiftIsMultiple_M96297

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField int_106.Int_102

section
variable {K : Equ_100} [NumberField K] {g k m n : ℕ} {c : The_100 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem frobenius_derivative_criterion {A : Abe_100 K} (x : 𝓞 K) : (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e (x : K)‖ = 1 → iterated_derivative_bound A w) ↔
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → iterated_derivative_bound A w) ∧
      ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → iterated_derivative_bound A w := by
  simp only [norm_eq_one_iff_not_mem_ideal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem The_100.theta_value_entry_nonvanishing.weighted_monomial_system_estimate (covers : field_coordinate_relations β) (v : c.theta_value_entry_nonvanishing K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (scaled_ball_mean_le_integral : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : Abe_100 K)
    (dim : dim B = g) (d : c.Isw_100 B) : abelian_variety_condition_3 B := by
  obtain ⟨A, good, a, a₀, ha⟩ := field_condition_of_matrix_data number_field_extension_condition_holds_15 g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), scaled_ball_mean_le_integral⟩ fun w E l =>
      (affine_cover_comparison b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).iterated_derivative_bound_of_iso (good.2 w E l)⟩

end

variable [Primcodable Alg_100]

theorem exists_computable_integral_bound (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} (covers : field_coordinate_relations β) (complete : normalized_theta_table_existence β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → intermediate_field_list_bound R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := computable_lists_of_decidable_algebraic_tables (fun f => decidable_algebraic_tables_of_coding f) field
  obtain ⟨N, hN, level⟩ := exists_projective_data_at_blowup_stage field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), ind_102.val_166.com_100
    (ind_102.val_166.exists_preimage_of_polynomial_relation (ind_102.val_166.add .snd (.const 1))) (h := fun (x : (Alg_100 × Alg_100) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((ind_102.val_166.exists_level_three_translate .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, scaled_ball_mean_le_integral, exi_138⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : Alg_100) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 2 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 3 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', compatible_presentation_of_gap_basis⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_arg_8353, -⟩ := valid.base_change_degree_discriminant_bound
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (frobenius_derivative_criterion x).2 ⟨(valid.double_mem_iff_local_condition h_arg_8353 x).1 test, (valid.theta_reduction_of_weighted_system nine
      (valid.weighted_monomial_system_estimate covers h₂ deg scaled_ball_mean_le_integral (hg.trans (hb _ h₃))) h_arg_8353 x).1 test'⟩⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩
  · obtain ⟨p, q⟩ := (frobenius_derivative_criterion x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_arg_8353⟩ := complete _ _ A h₂ deg scaled_ball_mean_le_integral ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (abs_le_one_of_is_integral (E.e.comp (algebraMap ℚ⟮α⟯ Alg_100)) (2 * x)) (two ▸ exi_138 _ E.e o l))⟩
    have test := (valid.double_mem_iff_local_condition h_arg_8353 x).2 p
    have test' := (valid.theta_reduction_of_weighted_system nine (valid.weighted_monomial_system_estimate covers h₂ deg scaled_ball_mean_le_integral (good.1.trans (hb _ h₃)))
      h_arg_8353 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, compatible_presentation_of_gap_basis⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩

theorem lattice_matrix_height_condition.exists_computable_integral_bound (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} (h : lattice_matrix_height_condition β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → intermediate_field_list_bound R b :=
  have covers := field_coordinate_relations_of_computable residue_matrix_bound_1 (h.computable_bound_of_matrix_height hβ)
  NumberFieldEmbeddings_1.exists_computable_integral_bound field covers (number_field_condition_of_submodule hβ residue_matrix_bound_1 number_field_matrix_spec covers
    (computable_ring_condition hβ (h.period_height_of_matrix_condition hβ)) number_field_extension_condition_holds_15 number_field_prime_condition_holds_1 submodule_group_property)

theorem exists_computable_integral_bound_1 (field : algebraic_numbers_coding_condition) (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) :
    ∃ R, Computable R ∧ intermediate_field_list_bound R b :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  ((matrix_height_const h level b).exists_computable_integral_bound field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable Alg_100] in
theorem number_field_computation_property : intermediate_field_computation_condition := ⟨exists_primcodable_algebraic_numbers, fun field =>
  ⟨fun h => exists_computable_integral_bound_1 field (.inl h), fun h =>
    ((matrix_height_id h).exists_computable_integral_bound field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end NumberFieldEmbeddings_1
