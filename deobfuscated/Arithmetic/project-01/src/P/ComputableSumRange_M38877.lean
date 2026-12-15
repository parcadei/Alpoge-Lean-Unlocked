import P.ExistsLimitModelOfCoprimeSequences_M23898
import P.SubIsRelativeDerivationIff_M83381
import P.FrobeniusDerivativeCriterion_M15881

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Module NumberField IntermediateField Eff_100 int_106.Int_102 ind_102.val_166
open private IsInvariantCoveringOn.graded_frame_lattice_transfer period_subgroup_matrix_condition.graded_frame_lattice_transfer lattice_rank_condition.integral_period_pairing from P.TorusApproximationOfLinearMaps_M29564

def number_field_extension_condition_96 : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  ∃ R : ℕ × (Alg_100 × Alg_100) × ℕ → List intermediate_field_type, Computable R ∧ ∀ (E b : ℕ) (α : Alg_100) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b (δ : ℚ⟮α⟯) A ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ M C, polynomial_growth_bounds_compatible M C → (∀ g, differential_dimension_bound g ∣ M g) → composite_degree_bound M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), CompatiblePolynomialPresentation x A

theorem exists_integral_matrix_compatibility {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, integral_matrix_compatibility_1 j E t := by
  obtain ⟨s, hs⟩ : (integral_matrix_subring j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (trace_mul_inverse_mul_transpose_mul E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (trace_mul_inverse_mul_transpose_mul E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem weighted_monomial_system_estimate {K : Equ_100} [NumberField K] (A : Abe_100 K) : abelian_variety_condition_3 A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (number_field_ideal_finset K A).1
  obtain ⟨Ω, fac, -⟩ := exists_arithmetic_period_data (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.exp_parameter_spec
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  obtain ⟨t, span⟩ := exists_integral_matrix_compatibility j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := valuation_cover_of_finite_data
  obtain ⟨I, -, i⟩ := matrix_condition_of_stronger_condition finite_group_factorial_bound
  obtain ⟨χ, hχ⟩ := (residue_matrix_bound_1 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ complex_structure_condition F.complex d := ⟨_, Nat.factorial_pos _,
    period_subgroup_matrix_condition.graded_frame_lattice_transfer fac F.flat_graded_frame F.kernel eve_101 (IsInvariantCoveringOn.graded_frame_lattice_transfer pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, IsPolarizationOfExponent F.complex E k := ⟨_, by positivity,
    lattice_rank_condition.integral_period_pairing (fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.flat_graded_frame F.kernel⟩
  obtain ⟨E', hle_121, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (polynomial_map_family_condition (dim A))) le_add_self
    (dual.integral_condition_of_dvd (Nat.dvd_factorial d₀ (by omega))) (hE.integral_condition_of_dvd (Nat.dvd_factorial k₀ (by omega)))
    (arithmetic_scheme_condition_holds_3 K A e _ F χ hχ E _ hE) fun s a ha => (number_field_matrix_spec K A A e _ F F a ha).1 s
  exact ⟨_, F.uniform_bound_on_compact_flats hχ hle_121 (Nat.factorial_ne_zero _) inv⟩

theorem lattice_matrix_height_condition.uniform_abelian_variety_bound {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : lattice_matrix_height_condition β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : Equ_100) [NumberField K] n N (A : Abe_100 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      abelian_variety_bound (β N) n A → ∃ k m, ∃ c : The_100 (dim A) k m,
        9 ∣ k ∧ c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H (n, N)) ∧ c.Isw_100 A := by
  obtain ⟨k, hk, log_height_ratio_le, covers⟩ := (field_coordinate_relations_of_computable residue_matrix_bound_1 (computable_of_matrix_bounds hβ number_field_matrix_spec arithmetic_scheme_condition_holds_3
    (computable_bound_of_matrix_height_1 hβ s) (matrix_condition_of_stronger_condition finite_group_factorial_bound))).det_imaginary_part_transform 6
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := ring_computable_of_bounded_growth hβ (computable_growth_of_matrix_height hβ matrix_condition_of_factorial_bound period_matrix_polynomial_height_bound s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, polynomial_level_bound N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, field_count_bound N (k N).factorial = l N :=
    ⟨_, by simp only [field_count_bound, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, submodule_bound_of_finite_ring_bounds (b N) (b N) = t N :=
    ⟨_, by unfold submodule_bound_of_finite_ring_bounds; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, finite_height_bound x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * field_count_bound x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [finite_height_bound, e₁, e₂, e₄]
    unfold submodule_bound_of_finite_ring_bounds
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd scaled_ball_mean_le_integral ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (scaled_ball_mean_le_integral.trans le)
  have window_of_bad_reduction := fun w E (o : N < TaggedMatrixPreservation.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK window_of_bad_reduction
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants N (field_count_bound N (k N).factorial) K A e _ F d₁ d₂ hK window_of_bad_reduction _
    (field_count_bound (dim A) (k N).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := NumberFieldEmbeddings_1.exists_bounded_abelian_variety_data residue_matrix_bound_1 number_field_matrix_spec number_field_extension_condition_holds_15 submodule_group_property cover
    (d₂.trans (hβ N)) hn d₃ ((number_field_prime_condition_holds_1 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (log_height_ratio_le N)), p, q, u⟩

theorem computable_sum_range_3 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computable_list_sum_3 (map (exists_preimage_of_polynomial_relation hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_field_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (composite_degree_bound M C) := by
  have p : Computable matrix_size_bound_4 := by
    unfold matrix_size_bound_4
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable IdealMatrices.number_field_degree_bound := by
    unfold IdealMatrices.number_field_degree_bound
    fun_prop
  have D := d.comp (add p (computable_sum_range_3 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computable_sum_range_3 n (add (mul (mul q q) (mul q q))
    (computable_sum_range_3 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem number_field_condition_20 : number_field_extension_condition_96 := by
  intro _ field
  obtain ⟨β, hβ, s, fil_101⟩ := exists_limit_model_of_coprime_sequences
  obtain ⟨H, hH, complete⟩ := s.uniform_abelian_variety_bound hβ
  obtain ⟨R, hR, search⟩ := computable_lists_of_decidable_algebraic_tables (fun f => decidable_algebraic_tables_of_coding f) field
  obtain ⟨N, hN, level⟩ := exists_projective_data_at_blowup_stage field
  have π : Computable fun x : (ℕ × (Alg_100 × Alg_100) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, polynomial_degree_condition.computable_flat_map_2 (exists_preimage_of_polynomial_relation (add (snd .snd) (.const 1))) (hR.comp (((exists_level_three_translate π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (exists_level_three_translate .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, scaled_ball_mean_le_integral, exi_138⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 2 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Alg_100) = 3 * ((x : ℚ⟮α⟯) : Alg_100) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', compatible_presentation_of_gap_basis⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_arg_8353, -⟩ := valid.base_change_degree_discriminant_bound
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (frobenius_derivative_criterion x).2
      ⟨(valid.double_mem_iff_local_condition h_arg_8353 x).1 test,
        (valid.theta_reduction_of_weighted_system nine (fun B _ _ => weighted_monomial_system_estimate B) h_arg_8353 x).1 test'⟩⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩
  · have hb := fil_101 M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (frobenius_derivative_criterion x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_arg_8353⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) scaled_ball_mean_le_integral ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (abs_le_one_of_is_integral (E.e.comp (algebraMap ℚ⟮α⟯ Alg_100)) (2 * x)) (two ▸ exi_138 _ E.e (by simpa using o) l))⟩
    have test := (valid.double_mem_iff_local_condition h_arg_8353 x).2 p
    have test' := (valid.theta_reduction_of_weighted_system nine (fun B _ _ => weighted_monomial_system_estimate B) h_arg_8353 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, compatible_presentation_of_gap_basis⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩

end NumberFieldEmbeddings_1
