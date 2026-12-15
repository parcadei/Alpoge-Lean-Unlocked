import P.PolynomialBaseCompatibility_M33792
import P.WeightedMonomialSystemBound_M62001

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : GradedCoefficientSystem f →+* base_field} {K : faltings_data}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    GradedCoefficientSystem f}
  {ζ : GradedCoefficientSystem f}

theorem relation_witness_level_comparison [DecidableEq base_field] {N M t : ℕ} (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : base_field} {w : paired_residue_indices (Fin g) t → paired_residue_indices (Fin g) N → base_field} :
      (relation_witness_matrix_condition ξ (M := M) w → ∃ y : paired_residue_indices (Fin g) M → base_field,
      (∀ r, ∃ l b, y r = w l b) ∧ finite_matrix_family_condition_2 ξ y ∧ ∀ l b,
        w l b = eval2_pderiv_sum_smul_map ξ y (integer_series_to_laurent l) ((M / N) • integer_series_to_laurent b)) ∧
        ∀ y : paired_residue_indices (Fin g) M → base_field, finite_matrix_family_condition_2 ξ y →
          (∀ l b, w l b = eval2_pderiv_sum_smul_map ξ y (integer_series_to_laurent l) ((M / N) • integer_series_to_laurent b)) →
          relation_witness_matrix_condition ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, h_mem_2487, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : paired_residue_indices (Fin g) M) : base_field :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : theta_coefficient M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [period_coordinate_eval_eq h_mem_2487, show residue_period_coordinates (0 : paired_residue_indices (Fin g) N) = 0 by
        ext <;> simp [residue_period_coordinates], pairing_action_one_zero, theta_coefficient,
          residue_vector_eq_inv_smul_period]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (finite_matrix_condition_iff_theta hL h₄ e.injective he).2 ⟨Ω, h_mem_2487, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, theta_coefficient_factor_relation hM hN h_mem_2487, hy, coordinate_factor_smul, map_optional_unit_monomial, he]
  · obtain ⟨e, he⟩ := primitive_root_iff_exists_embedding.1 (h.is_primitive_root_of_matrix_condition hM)
    obtain ⟨Ω, h_mem_2487, c, c₀, hc⟩ := (finite_matrix_condition_iff_theta hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, h_mem_2487, c₀, fun l b => by
      rw [theta_coefficient_factor_relation hM hN h_mem_2487, hc, coordinate_factor_smul, hw, map_optional_unit_monomial, he]⟩

theorem integral_basis_place_estimate (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (aeval_unramified_of_derivations_eq_zero : ∀ z ∈ K,
      place_action_condition ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p), ν < p → ‖ι (2 * basis_coordinates_to_algebraic β δ)‖ = 1)
    (real : GaloisRestrictionWitness (eq_zero_of_infinite_zeros_fwd_diff f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, ContractingGradedExpansion H z → ∃ x ∈ graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B), φ x = z) :
    (∀ x ∈ encode_role_coordinates g k κ q T δ H B ζ, ∃ c, x.PolynomialBaseCompatibility φ β c ∧ c.theta_value_entry_nonvanishing K ν ∧
      c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) ∧
      c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) ∧ c.InvariantPairApproximation (φ ζ) q R) ∧
      ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing K ν → c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) →
        c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) →
        c.InvariantPairApproximation (φ ζ) q R → c.projective_point_field_condition H →
          ∃ x ∈ encode_role_coordinates g k κ q T δ H B ζ, ∀ A : AbelianVariety_2 K, c.Isw_100 A →
            CompatiblePolynomialPresentation (x.2.2.relative_differential_annulus_bound β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = basis_coordinates_to_algebraic β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [basis_coordinates_to_algebraic, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have is_term_eval_section {w} := relation_witness_level_comparison (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * extension_degree_bound g k)
    (matrix_dimension_le_extension_degree g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [encode_role_coordinates, graded_coefficient_bound, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, congruent_iff_exists_smul, zero_add]
  refine ⟨?_, fun m c valid two three exists_integral_tuple_of_valuation_bound small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ aeval_unramified_of_derivations_eq_zero (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, weighted_monomial_system_bound (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      is_term_eval_section.2 _ ((finite_matrix_condition_map_iff real.injective).2 a.1.2) fun _ _ => map_optional_unit_monomial ..⟩
  have : NeZero (16 * k * extension_degree_bound g k) := ⟨by simp [extension_degree_bound, polynomial_level_bound, k₀]⟩
  obtain ⟨y', hy, null, exists_integral_matrix_of_real_roots⟩ := is_term_eval_section.1 exists_integral_tuple_of_valuation_bound.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : ContractingGradedExpansion H z) :
    ∃ u ∈ SignedPairingIdentities.bounded_rational_vectors T ((H + 1) ^ (3 * n)), basis_coordinates_to_algebraic β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, mem_signed_pairing_finset table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o local_congruence_of_intertwining e₃ using fun i => coord (valid.exists_bounded_rational_representation.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.exists_bounded_rational_representation.2 _ (c.filtered_piece_le_homogeneous_image.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.filtered_piece_le_homogeneous_image.get_mem i, μ, rfl⟩)))
  have filtered_piece_le_homogeneous_image : c.filtered_piece_le_homogeneous_image = List.ofFn fun i => basis_coordinates_to_algebraic β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have sta_101 : theta_table_of_lists φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (The_100.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (map_optional_unit_monomial ..).trans (exists_integral_matrix_of_real_roots l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) filtered_piece_le_homogeneous_image.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : paired_residue_indices (Fin g) (16 * k), integer_series_to_laurent a' = (2 * k) • integer_series_to_laurent a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [integer_series_to_laurent, funext_iff]⟩
    rw [← z₂ a a' u, exists_integral_matrix_of_real_roots, u, smul_smul, graded_system_of_relations, map_optional_unit_monomial,
      show extension_degree_bound g k / 8 = extension_degree_bound g k / (16 * k) * (2 * k) by
      rw [extension_degree_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.filtered_piece_le_homogeneous_image.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨local_congruence_of_intertwining, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (exists_integral_tuple_of_valuation_bound.exponent a ha), y, my,
      graded_bound_of_theta_reduction real hκ ne (num δ ▸ int) ((finite_matrix_condition_map_iff real.injective).1 null)
        (sta_101.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, weighted_monomial_system_bound (funext e₃).symm filtered_piece_le_homogeneous_image⟩
  all_goals rwa [sta_101, num]

omit [NumberField K] in
theorem exists_graded_coefficient_model (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * extension_degree_bound g k ^ 2 ≤ H) (field : graded_coefficient_principle T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → GradedCoefficientSystem f) (ζ : GradedCoefficientSystem f)
      (φ : GradedCoefficientSystem f →+* base_field),
      GaloisRestrictionWitness (eq_zero_of_infinite_zeros_fwd_diff f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, ContractingGradedExpansion H z → ∃ x ∈ graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * extension_degree_bound g k ^ 2) ∧
          flatten_form_family (explicit_form_families T δ g k q d H B) = explicit_constant_set (eq_zero_of_infinite_zeros_fwd_diff f B) κ q d
            (encode_role_coordinates g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * extension_degree_bound g k ^ 2 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have mem := flatten_form_family_mem (S := explicit_form_families T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, h_loc_19066, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.exists_affine_lattice_preimage table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot base_field (2 * extension_degree_bound g k ^ 2)
    obtain ⟨ζ, h_loc_1313, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h_loc_19066, h_loc_1313⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.exists_affine_lattice_preimage table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
