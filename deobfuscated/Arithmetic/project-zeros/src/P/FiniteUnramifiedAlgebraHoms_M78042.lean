module

public import P.ExistsGaloisSeriesExtension_M28332
public import P.SubgroupCharacterSeriesFormula_M98843
public import P.EntireExtensionIdentity_M73415
public import P.ExistsHalfPlaneBoundedFactor_M55677
public import P.SummableGaloisDirichletTerm_M90468
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound.FiniteCharacterGroup

open NumberField Complex

theorem norm_finite_character_1 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem finite_unramified_algebra_homs (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def subgroup_fintype (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def complex_character_fintype (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := finite_unramified_algebra_homs H
  Fintype.ofFinite _

attribute [local instance] subgroup_fintype complex_character_fintype

section indexed_polynomial_space

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def subgroup_character_value (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem induced_character_inv (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    subgroup_character_value σ⁻¹ k = starRingEnd ℂ (subgroup_character_value σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [subgroup_character_value]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (norm_finite_character_1 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [subgroup_character_value]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem cyclic_character_expansion (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, subgroup_character_value σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [subgroup_character_value]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [subgroup_character_value]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_conj_mul_character_order (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (character_order ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [character_order]
  · intro ψ _ h
    simp [character_order, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end indexed_polynomial_space

theorem cyclic_character_inversion {G : Type} [Group G] [Fintype G] (torsion_points : cyclic_character_sum_eq_centralizer_card_ite) (hMI : subgroup_character_average_identity)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := torsion_points G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem character_order_zero_or_one {H : Type*} [Group H] (ψ : H →* ℂˣ) : character_order ψ = 0 ∨ character_order ψ = 1 := by
  unfold character_order
  split_ifs <;> simp

theorem deriv_of_pow_mul_exp {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (h_loc_1940 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem exists_involutive_conjugation (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end ExtendedRiemannHypothesis_1.ideal_growth_bound.FiniteCharacterGroup

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField Complex FiniteCharacterGroup

attribute [local instance] FiniteCharacterGroup.subgroup_fintype FiniteCharacterGroup.complex_character_fintype

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem finite_galois_prime_expansion (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (int_109 : dirichlet_series_condition)
    (h_loc_1282 : com_125.dedekind_zeta_condition_1) (h_loc_14536 : absolute_value_valuation_compatibility_6) (torsion_points : cyclic_character_sum_eq_centralizer_card_ite) (hMI : subgroup_character_average_identity) :
    Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight M)) := by
  choose F h_diff_80 h_monic_44 polynomial_index_type_3 automorphic_norm_condition h_ne_zero_193 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    exists_galois_series_extension hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    FiniteModularConfigurations.exists_bounded_euler_factor hR k.1 k.2
  choose h_le_3797 h_loc_1940 h_arg_12295 h_arg_4473 h_mem_2178 using hE
  choose extend_local_section h_loc_3752 using h_arg_12295
  choose block_matrix_complexity_bound h_loc_15537 h_arg_4557 using h_arg_4473
  choose intermediate_field_matrix_condition_8 intermediate_field_matrix_2 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    FiniteModularConfigurations.galois_series_bounded_on_half_plane (subgroup_character_value_1 k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := exists_involutive_conjugation φ
  have hei_109 : ∀ k (t : ℝ), Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have twisted_real_part_cosine_bound : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, h_monic_44 k _ (by rw [twisted_real_part_cosine_bound]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ character_order k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-intermediate_field_matrix_condition_8 k) ≤ Real.exp (galois_series (subgroup_character_value_1 k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := intermediate_field_matrix_2 k (2 + t * I) (by rw [twisted_real_part_cosine_bound])
      have := Complex.abs_re_le_norm (galois_series (subgroup_character_value_1 k.1 k.2) (2 + t * I))
      have := neg_abs_le (galois_series (subgroup_character_value_1 k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := h_arg_4557 k (2 + t * I) (by rw [twisted_real_part_cosine_bound])
    calc Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k
        ≤ (1 * Real.exp (galois_series (subgroup_character_value_1 k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (h_loc_15537 k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have h_ne_zero_134 : ∀ k, 0 < Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k := fun k => mul_pos (Real.exp_pos _) (h_loc_15537 k)
  obtain ⟨C, analytic_geometry, hCF, h_arg_9699⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |polynomial_index_type_3 k| * |extend_local_section k| ≤ C) ∧
      ∀ k, (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (h_ne_zero_134 k).le)
    have h_loc_5629 : ∀ k, |polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹ ≤
        ∑ k, (|polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|polynomial_index_type_3 k| * |extend_local_section k| + (Real.exp (-intermediate_field_matrix_condition_8 k) * block_matrix_complexity_bound k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := h_loc_5629 k
      have := inv_nonneg.2 (h_ne_zero_134 k).le
      linarith
    · have := h_loc_5629 k
      have := mul_nonneg (abs_nonneg (polynomial_index_type_3 k)) (abs_nonneg (extend_local_section k))
      linarith
  obtain ⟨B, h_le_3745⟩ : ∃ B : ℝ, ∀ k, automorphic_norm_condition k ≤ B :=
    ⟨∑ k, |automorphic_norm_condition k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |automorphic_norm_condition k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have exh_100 : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (character_order k.2 : ℂ) / (s - 1) + deriv (galois_series (subgroup_character_value_1 k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => deriv_of_pow_mul_exp (character_order_zero_or_one k.2) hs
      (FiniteModularConfigurations.has_deriv_at_galois_series (subgroup_character_value_1 k.1 k.2) hs).differentiableAt.hasDerivAt
      ((h_le_3797 k) s) (h_loc_1940 k s (by linarith)) (h_monic_44 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := subgroup_character_value
    C := C
    B := B
    exists_polynomial_of_growth := fun k => (h_diff_80 k).mul (h_le_3797 k)
    differential_condition_on := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, h_loc_23822, h_arg_11043⟩ := subgroup_character_series_formula hH hR k.1 k.2 (F k) (h_diff_80 k) (h_monic_44 k) φ τ hτ
      have eva_108 := entire_extension_identity hH hR int_109 h_loc_1282 h_loc_14536 k.1 k.2 (F k) (h_diff_80 k) (h_monic_44 k) φ τ hτ a b ha hb Ξ h_loc_23822
        h_arg_11043 s hs.ne'
      rw [h_arg_11043 s (by linarith)] at eva_108
      exact mul_ne_zero (right_ne_zero_of_mul eva_108) (h_loc_1940 k s (by linarith))
    finrank_span_aeval_le := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := h_ne_zero_193 k s (by linarith)
      have hE := h_loc_3752 k s hs
      have hp : (1 + ‖s‖) ^ automorphic_norm_condition k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (h_le_3745 k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ automorphic_norm_condition k := Real.rpow_nonneg (by linarith) _
      have tan_101 : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|polynomial_index_type_3 k| * (1 + ‖s‖) ^ B) * |extend_local_section k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) tan_101)
            calc ‖F k s‖ ≤ polynomial_index_type_3 k * (1 + ‖s‖) ^ automorphic_norm_condition k := hF
              _ ≤ |polynomial_index_type_3 k| * (1 + ‖s‖) ^ automorphic_norm_condition k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |polynomial_index_type_3 k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|polynomial_index_type_3 k| * |extend_local_section k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) tan_101
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (hei_109 k t)
      exact (one_div_le analytic_geometry (h_ne_zero_134 k)).2 (by rw [one_div]; exact h_arg_9699 k)
    ring_eq := induced_character_inv
    specializes_to_endomorphism_polynomial := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, subgroup_character_value σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (FiniteModularConfigurations.padic_abelian_variety_condition.summable_galois_dirichlet_term σ hs).hasSum using 1
      change _ = galois_series_1 σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (character_order ψ : ℂ) / (s - 1) -
              ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g * galois_series_1 g s := by
        intro ψ
        have h := h_mem_2178 ⟨_, ψ⟩ s hs
        rw [exh_100 ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [cyclic_character_expansion σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((character_order ψ : ℂ) / (s - 1) -
              ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g * galois_series_1 g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (character_order ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, subgroup_character_value_1 (Subgroup.zpowers σ) ψ g * galois_series_1 g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := cyclic_character_inversion torsion_points hMI σ (fun g => galois_series_1 g s)
        (fun x => FiniteModularConfigurations.galois_function_conjugation σ x s)
      beta_reduce at h2
      rw [e1, sum_conj_mul_character_order, h2]
      field_simp
      ring }⟩

end ExtendedRiemannHypothesis_1.ideal_growth_bound
