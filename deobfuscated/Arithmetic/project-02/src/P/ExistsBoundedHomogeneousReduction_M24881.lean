import P.BoundedConstantBelongsToLocalization_M17723

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Module IsLocalRing ValuedLinearIndependence_1 Filter
open scoped Classical

namespace PadicValuationIdentities
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → PadicComplexValuation K L}

theorem exists_finite_iterate_representatives (h : UniformFinitenessHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q₀) (y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values)
    (h1 : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error x = y V := by
  obtain ⟨ist_101, ite_101, hV, hb, -⟩ := h.basic K L W hW
  have ite_102 : ∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values := fun V => (hV V).1
  obtain ⟨hfin, -, -, exists_uniform_arithmetic_bound_1, exists_uniform_valuation_constant_1, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, log_height_add_le_of_finrank_le⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.2.1 (b.1.dist_le_of_rare_residue_error f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (eventually_mem_theta_translate (φ := V.dist_le_of_rare_residue_error f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (exists_le_degree_pole_part_add_nsmul (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.filtration_data_of_injective_cast V))).exists
  obtain ⟨c, matrix_reduction_of_auxiliary_bounds, continuous_dbar_norm_sq_sum, block_matrix_complexity_bound⟩ := log_height_add_le_of_finrank_le c₀ c₀ n
  have pole : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → f ∉ b.exists_column_choice_for_det_product f →
      b.2.ev (y b.1 / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) = 0 := fun b on e => by
    have := one_le_pole_part_of_not_le_one fun s => e (mem_of_mem_generated_subring (.inl rfl) (ring b on s) (coordinate_mem_generated_field rfl))
    refine b.2.eval_eq_quadratic_remainder ?_
    rw [map_zero, sub_zero]
    refine valuation_div_lt_one_of_exp_bound (b.1.residue_ne_zero_iff_valuation_eq_one.2 (c.unit b on)) ?_ (mem_divisor_space_iff.1 (hn _ on).1 b.2)
    rw [← c.closed b on, block_matrix_complexity_bound, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [block_matrix_complexity_bound, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [block_matrix_complexity_bound, E₀ _ on]
      exact theta_translate_mono (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on finset_condition_4 e => by
      by_cases s : f ∈ b.exists_column_choice_for_det_product f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.exists_column_choice_for_det_product f) = 1 := by rw [matrix_reduction_of_auxiliary_bounds, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, ValuationExtensionWithFrame.pow_succ_le_sup, ValuationExtensionWithFrame.pow_succ_le_sup, div_one, div_one]
        exact h2 b (huniq b b' on finset_condition_4 e ne).1 b' (huniq b' b finset_condition_4 on e.symm (Ne.symm ne)).1
          ((h.integral_valuation_test K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' finset_condition_4 (e ▸ s)]⟩
  refine ⟨x, (exists_uniform_valuation_constant_1 x).2 ⟨(exists_uniform_arithmetic_bound_1 x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [continuous_dbar_norm_sq_sum, D₀, pole_part_eq_zero_of_le_one e] using mem_divisor_space_iff.1 hx Q

theorem uniform_bound_at_transcendental_place (h : UniformFinitenessHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q₀) (b : PolynomialIdentityWitness L W)
    (on : b.1 ∈ exists_bounded_irreducible_cover W f) (off : b ∉ ν.N) (Q : PadicComplexValuation K L) (hQ : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = b.exists_column_choice_for_det_product f) (u : L)
    (hu : u ∈ b.exists_column_choice_for_det_product f) (o : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error u) = 1) (z : Q.1 u < 1) :
    (∃ c : ResidueDerivationData_1 W f, c.D = field_range_le_of_ratios_generate Q ∧ c.E b.1 = field_range_le_of_ratios_generate b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.valuation_pow_degree_le_of_total_degree_le u = 1 ∧
      ∀ Q' : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q') = b.exists_column_choice_for_det_product f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨ist_101, ite_101, hV, hb, hs⟩ := h.basic K L W hW
  have ite_102 : ∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values := fun V => (hV V).1
  obtain ⟨-, huniq, exists_weighted_homogeneous_monic_relation, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → b' = b := fun b' finset_condition_4 e =>
    by_contra fun ne => off (huniq b b' on finset_condition_4 e.symm (Ne.symm ne)).1
  have tendsto_inv_pow_at_top_zero : b.1.dist_le_of_rare_residue_error u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at o
  have v1 := b.1.residue_ne_zero_iff_valuation_eq_one.1 tendsto_inv_pow_at_top_zero
  have u0 : u ≠ 0 := fun e => tendsto_inv_pow_at_top_zero (e ▸ b.1.ad_mul_vec_eq_zero_map)
  let c : ResidueDerivationData_1 W f :=
    { t := fun O => if O = b.exists_column_choice_for_det_product f then u⁻¹ else 1
      D := (exists_monic_division_degree_bound K u).filter fun Q' => exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q') = b.exists_column_choice_for_det_product f
      E := Pi.single b.1 (field_range_le_of_ratios_generate b.2)
      unit := fun b' finset_condition_4 => by
        split_ifs with e
        · rw [only b' finset_condition_4 e, map_inv₀, v1, inv_one]
        · exact map_one _
      tangent_finrank_eq_trdeg_of_adjoin_eq_top := fun Q' => by
        rw [Finsupp.filter_apply, local_order_eq_valuation_exponent]
        split_ifs <;> simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
      closed := fun b' finset_condition_4 => by
        split_ifs with e
        · rw [only b' finset_condition_4 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.red_inv_of_valuation_one v1, ← o]
          simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
        · rw [ValuationExtensionWithFrame.pow_succ_le_sup, show b'.2.valuation_pow_degree_le_of_total_degree_le 1 = 0 by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have continuous_dbar_norm_sq_sum : ∀ Q', c.D Q' = if exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q') = b.exists_column_choice_for_det_product f then Q'.valuation_pow_degree_le_of_total_degree_le u else 0 := fun Q' => by
    rw [← local_order_eq_valuation_exponent]; rfl
  have c1 : c.E b.1 = field_range_le_of_ratios_generate b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [exists_weighted_homogeneous_monic_relation c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q') = b.exists_column_choice_for_det_product f → Q'.1 u < 1 → field_range_le_of_ratios_generate Q' = c.D := fun Q' e z' =>
    eq_of_le_of_degree_le (fun R => by
      rw [continuous_dbar_norm_sq_sum, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.valuation_factor_pos_of_finite u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.valuation_exponent_nonneg u).2 (((hs R).2 u).2.1.1
          ((h.integral_valuation_test K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := continuous_dbar_norm_sq_sum Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem exists_bounded_homogeneous_reduction (h : UniformFinitenessHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q₀) (b : PolynomialIdentityWitness L W)
    (on : b.1 ∈ exists_bounded_irreducible_cover W f) (off : b ∉ ν.N) (Q : PadicComplexValuation K L) (hQ : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = b.exists_column_choice_for_det_product f) :
    ∃ u ∈ b.exists_column_choice_for_det_product f, b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨ist_101, ite_101, hV, hb, hs⟩ := h.basic K L W hW
  have ite_102 : ∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨h_loc_2874, ⟨c₀, -, -, E₀⟩, log_height_add_le_of_finrank_le⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    exists_le_degree_pole_part_add_nsmul (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.filtration_data_of_injective_cast V)).exists
  obtain ⟨c, -, -, block_matrix_complexity_bound⟩ := log_height_add_le_of_finrank_le c₀ c₀ n
  have hd : ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g + 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree := fun V on => by
    rw [block_matrix_complexity_bound, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, mixed_anticommutator_eq_scaled_delta, frame_residual⟩ := exists_section_with_prescribed_valuation h.exists_nonsingular_derivative_matrix (c.E b.1) (exists_nearby_value_with_bounded_finset ν.N b.1) (P := b.2) (mt mem_glued_image_iff.1 off)
    (le_trans (add_le_add_right (root_fiber_cardinality ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values) b'.1 / b'.1.dist_le_of_rare_residue_error (c.t (b'.exists_column_choice_for_det_product f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.eval_eq_quadratic_remainder ?_
      rw [map_zero, sub_zero]
      refine valuation_div_lt_one_of_exp_bound (V'.residue_ne_zero_iff_valuation_eq_one.2 (c.unit ⟨V', P'⟩ on)) ?_ (frame_residual P' (mem_glued_image_iff.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.eval_eq_quadratic_remainder (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ h_loc_3098 h_loc_11235 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ h_loc_3098 h_loc_11235 e ne).1, zero _ (huniq _ _ h_loc_11235 h_loc_3098 e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.exists_column_choice_for_det_product f) ∈ b.exists_column_choice_for_det_product f :=
    ((h_loc_2874 c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.exists_column_choice_for_det_product f) = u at mem
  have o : b.2.1 (b.1.dist_le_of_rare_residue_error u) = WithZero.exp (-1) := by
    rw [← hu, b.1.reduction_div_of_unit (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, mixed_anticommutator_eq_scaled_delta,
      b.2.valuation_eq_exp_neg_valuation_exponent (b.1.residue_ne_zero_iff_valuation_eq_one.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.integral_valuation_test K L W hW f ν.tr _ (hb b).1
  have h_loc_9419 : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨h_loc_9419, ValuationExtension_1.valuation_comparison_of_uniformizer.2 o.le⟩))
  have scale_by_seven_fifths : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 definable_formula_exists_arrays.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (bounded_constant_belongs_to_localization scale_by_seven_fifths), ?_, Q.from_spec_eval_of_is_affine_open bracket_quadratic_form_le⟩
  rw [b.1.red_sub h_loc_9419 ((b.1.above _).2 scale_by_seven_fifths), b.1.map_algebra_map_eq_algebra_map_residue ⟨_, scale_by_seven_fifths⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 definable_formula_exists_arrays), map_zero, sub_zero, order_eq_neg_exponent o, neg_neg]

end PadicValuationIdentities

theorem matrix_row_of_uniform_finiteness (h : UniformFinitenessHypotheses) : matrix_row_condition := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨PadicValuationIdentities.exists_finite_iterate_representatives h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (PadicValuationIdentities.uniform_bound_at_transcendental_place h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := PadicValuationIdentities.exists_bounded_homogeneous_reduction h hW ν b on off Q hQ
  exact (PadicValuationIdentities.uniform_bound_at_transcendental_place h hW ν b on off Q hQ u hu o z).1

end w_arith.UniformTestBounds
