module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223
public import P.RamificationBoundSumEqFourMul_M59774
public import P.ErrorLeInvTwoPow_M94320
public import P.RecursiveCompositionSizeLe_M00555
import P.PowerWindowEndpointBound_M32131

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem iterate_jump_absorbs_iterate {G : ℕ → ℕ} (hG : Num_100 G) {b x : ℕ} (hx : x ≤ jump_1^[2] G (G^[35] b)) :
    x ≤ jump_1^[6] G b := by
  have h₁ : G^[35] b ≤ (jump_1^[2] G)^[1] b :=
    hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (jump_1^[2] G)^[2] b := hG.le_iterate_jump_succ (k := 2) le_rfl (hx.trans ((hG.prime_power_window_iterate_jump_1 2).1 h₁))
  exact hG.le_jump_iterate_of_le (hG.le_jump_succ_of_le_iterate (n := 2) (by norm_num) h₂) (by norm_num)

private theorem mem_compatible_sections_unit {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ compatible_sections_subring (fun _ : Unit => F) (fun _ => J) :=
  compatible_sections_subring.valuation_base_change_of_order_one.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem ApproximateRootTranslations.prescribed_local_norm_bound {G : ℕ → ℕ} (hG : Num_100 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : ApproximateRootTranslations g d} {J B : ℝ} {e : Fin (dimension_degree_bound g d) → X.K} (hX : X.dedekind_uniform_bound (genus_dimension g))
    (blo_104 : X.size ≤ J) (he : X.PrescribedLocalNorms J e)
    (h : ∀ s : WeightedBasisData, s.SeparatedBasisData → s.UniformBasisBound (jump_1^[6] G b) → ∀ V : WeightedTranslationFamily s d Unit,
      V.UniformBasisBound (jump_1^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).period_subring_compatibility B) :
    X.period_subring_compatibility B := by
  classical
  have hcov : ∃ (la la' : FiniteSetWithZeroAndFinset g d) (E₀ E₁ : X.F[X][Y]), X.labelled_polynomial_condition e la E₀ ∧ X.labelled_polynomial_condition e la' E₁ ∧
      X.field_coordinate_relations e la la' E₀ E₁ ∧
      ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L, P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (monomial_triple e la 0)) + X.polarization_single_add_sub P ≤ 1 :=
    ApproximateRootTranslations.exists_related_labelled_polynomials hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, h_loc_16118, h_loc_9427, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ FiniteSetWithZeroAndFinset g d → FiniteSetWithZeroAndFinset g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.labelled_polynomial_condition e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.labelled_polynomial_condition e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, h_loc_16118⟩
      · exact ⟨_, h_loc_9427⟩
    · by_cases hga : ∃ E, X.labelled_polynomial_condition e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, h_loc_16118⟩ : ∃ E, X.labelled_polynomial_condition e la E)
  let derivation_bound_of_polynomial_system : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (recursive_matrix_polynomial_data (2 * (8 * g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, h_loc_15793⟩ := exists_distinct_representatives fun i j => derivation_bound_of_polynomial_system i = derivation_bound_of_polynomial_system j
  obtain ⟨hinj, szp_100⟩ := h_loc_15793 X.F derivation_bound_of_polynomial_system fun _ _ => Iff.rfl
  have rea_104 : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := szp_100 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := szp_100 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h_le_515 => by
      rw [h_le_515, hk₁] at hk₀
      simp [derivation_bound_of_polynomial_system] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := eight_mul_genus_sub_eight_le_iterate hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.mat_101 (hG.exists_uniform_auxiliary_threshold (x := 2) (i := 2) (by norm_num))
      (hG.pow_le_span_bounded_monomials hn (hG.exists_uniform_auxiliary_threshold (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.lev_100 hsq (hG.exists_uniform_auxiliary_threshold (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ FiniteSetWithZeroAndFinset g d) ≤ G^[9] b :=
    hG.card_sum_le_iterate (hG.card_fin_le_iterate (hG.exists_uniform_auxiliary_threshold (x := 2) (i := 6) (by norm_num))) (power_product_le_geometric_bound hG hg₀ hd₀)
  obtain ⟨FilteredRationalSection, _, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity, β, basis, weight_basis, h_loc_20098, h_loc_17078, hme_109, hsize⟩ :=
    exists_filtered_rational_section_1 hG (i := 9) hg (Fin 2 ⊕ FiniteSetWithZeroAndFinset g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.factorial_mul_exp_pow_le hsq) (by omega))
  let s : WeightedBasisData := ⟨⟨g, hg, Fin 2 ⊕ FiniteSetWithZeroAndFinset g d, Sum.inl, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩, β, basis,
    weight_basis⟩
  have hsize' : s.UniformBasisBound (jump_1^[6] G b) :=
    hsize.mono (hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, h_loc_722, h_mem_1968⟩ : ∃ C : LocalPolynomialData (s := s) γ X e,
      C.π = recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) E₀)) ∧
        C.a = fun k => derivation_bound_of_polynomial_system (first (Fin.cast h_loc_20098 k)) := by
    refine ApproximateRootTranslations.compare_labelled_polynomials (s := s) γ hγ h_loc_16118 h_loc_9427 hC hS h_loc_17078 (h_loc_20098 ▸ rea_104)
      (hinj.comp (Fin.cast_injective h_loc_20098)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := szp_100 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_loc_20098.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := ApproximateRootTranslations.exists_local_ball_pair hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have h_loc_20923 : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size E₀ ≤ G^[5 + 30] b :=
    ApproximateRootTranslations.labelled_polynomial_condition.power_window_endpoint_bound hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (genus_dimension_le_iterate_add_five hG hg₀)
      he.toBoundedSectionGenerators h_loc_16118
  obtain ⟨hπ, com_102⟩ := recursive_composition_size_le (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) h_loc_20923
  let V : WeightedTranslationFamily s d Unit :=
    { eq_zero_of_grid_vanishing := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => blo_104
      admissible := fun _ => he
      pow_mul_aeval_mem_graded := fun _ => mem_compatible_sections_unit J _
      weighted_phase_mem := fun _ => mem_compatible_sections_unit J _ }
  have hV : V.UniformBasisBound (jump_1^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size C.π ≤ _
      rw [h_loc_722]
      exact iterate_jump_absorbs_iterate hG hπ
    · show (field_weight_filtration X.F J).size (C.a k) ≤ _
      rw [h_mem_1968]
      show (field_weight_filtration X.F J).size (derivation_bound_of_polynomial_system (first (Fin.cast h_loc_20098 k))) ≤ _
      generalize first (Fin.cast h_loc_20098 k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [derivation_bound_of_polynomial_system, Fin.append_left]
        exact iterate_jump_absorbs_iterate hG (com_102 i)
      · have h0 : (field_weight_filtration X.F J).size (derivation_bound_of_polynomial_system (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [derivation_bound_of_polynomial_system]
          · simp [derivation_bound_of_polynomial_system]
        exact hG.le_iterate_jump 6 h0
  exact h s hme_109 hsize' V hV rfl rfl

end w_arith.scalar_extension_condition_1
