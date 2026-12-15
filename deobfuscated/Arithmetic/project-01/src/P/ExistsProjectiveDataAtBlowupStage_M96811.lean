import P.PeriodCoverRepresentation_M61647
import P.ThetaValueCompatibilityOfFamily_M87735
import P.UniformizationKernelComparison_M23069

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField int_106.Int_102

section
variable {K : Equ_100} [NumberField K] {g k m n : ℕ} {c : The_100 g k m} {A : Abe_100 K}

omit [NumberField K] in
theorem norm_eq_one_iff_not_mem_ideal {w : Pad_200 K} (E : TaggedMatrixPreservation w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (abs_le_one_of_is_integral (E.e.comp (algebraMap K Alg_100)) x)⟩

theorem The_100.theta_value_entry_nonvanishing.double_mem_iff_local_condition (v : c.theta_value_entry_nonvanishing K n) (d : c.Isw_100 A) (x : 𝓞 K) :
    c.ThetaValueCompatibility K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → iterated_derivative_bound A w := by
  have odd {w : Pad_200 K} (E : TaggedMatrixPreservation w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ Isr_100 w 2 := fun o =>
    (norm_eq_one_iff_not_mem_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [Isr_100] using o))
  refine ⟨fun h w E u => (v.period_cover_representation d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_eq_one_iff_not_mem_ideal E' _).2 ((norm_eq_one_iff_not_mem_ideal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.eventual_prime_sum_estimate a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : TaggedMatrixPreservation (pol_102 (ι.comp (algebraMap K Alg_100))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.period_cover_representation d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable Alg_100]

theorem exists_projective_data_at_blowup_stage (field : algebraic_numbers_coding_condition) : ∃ N : (Alg_100 × Alg_100) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : Alg_100) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : ind_102.val_166.ComputableAlgebraicArithmetic := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := ind_102.PolynomialExtensions.exists_measurable_bounded_enclosure
  obtain ⟨Φ, hΦ, d⟩ := ind_102.degree_discriminant_bound_of_expression
  have h : Computable fun x : (Alg_100 × Alg_100) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    ind_102.val_166.snd (hS.comp (Computable.list_cons.comp (ind_102.val_166.exists_level_three_translate .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (ind_102.val_166.snd .fst)) (.const []))))
  refine ⟨_, ind_102.val_166.add (ind_102.val_166.add (ind_102.val_166.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => one_le_norm_embedding_of_mem ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (ind_102.polynomial_expression_bound_equiv (algebraMap ℚ⟮α⟯ Alg_100)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem exists_computable_iteration_bound (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} (complete : effective_subfield_condition β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → bounded_field_list R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := computable_tests_of_decidable_tables (fun f => decidable_algebraic_tables_of_coding f) field
  obtain ⟨N, hN, level⟩ := exists_projective_data_at_blowup_stage field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), ind_102.val_166.com_100
    (ind_102.val_166.exists_preimage_of_polynomial_relation (ind_102.val_166.add .snd (.const 1)))
    (h := fun (x : (Alg_100 × Alg_100) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((ind_102.val_166.exists_level_three_translate (ind_102.val_166.exists_level_three_translate .fst)).pair (field.2.comp (.const 2) (ind_102.val_166.snd (ind_102.val_166.exists_level_three_translate .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, scaled_ball_mean_le_integral, exi_138⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, compatible_presentation_of_gap_basis⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_arg_8353, -⟩ := valid.base_change_degree_discriminant_bound
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.double_mem_iff_local_condition h_arg_8353 x).1 (hx ▸ test)⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩
  · obtain ⟨k, m, c, valid, small, h_arg_8353⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) scaled_ball_mean_le_integral
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ abs_le_one_of_is_integral (E.e.comp (algebraMap ℚ⟮α⟯ Alg_100)) (2 * x)) (exi_138 _ E.e o l))⟩
    obtain ⟨y, hy, compatible_presentation_of_gap_basis⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.double_mem_iff_local_condition h_arg_8353 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩

theorem exists_computable_integral_bound_2 (field : algebraic_numbers_coding_condition) (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) :
    ∃ R, Computable R ∧ bounded_field_list R b :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  (exists_computable_iteration_bound field ((matrix_height_const h level b).field_condition_of_computable (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable Alg_100] in
theorem number_field_computability : computable_algebraic_lists_of_coding := fun field => ⟨fun h => exists_computable_integral_bound_2 field (.inl h), fun h =>
  (exists_computable_iteration_bound field ((matrix_height_id h).field_condition_of_computable .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end NumberFieldEmbeddings_1
