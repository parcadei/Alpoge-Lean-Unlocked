module
public import P.ExistsSubstitutionDifference_M31310
public import P.RegularElementInSpanModPrincipal_M11189
public import P.DerivativePermutationIff_M23106

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

private theorem exists_nonzero_avoiding_finite_submodules {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem exists_compatible_nonzero_rank_index (h_loc_1568 : rank_parameter_condition g M) :
    ∃ σ₀ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ₀ ∧ (rank_reindex_matrix M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨σ₀, h_ne_zero_819, eva_108⟩ := h_loc_1568.2 _ ht
  obtain ⟨x, h_loc_24550, hx1⟩ := exists_siegel_lift_with_value ht 1
  refine ⟨σ₀, h_ne_zero_819, fun h => eva_108 ?_⟩
  have wed_100 : w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x (rank_reindex_matrix M σ₀).1 = 0 := by rw [h, map_zero]
  have height_bound_prod : (rank_reindex_matrix M σ₀).1 = ∏ s, theta_constant M (σ₀ s) := by
    simp [rank_reindex_matrix]
  rw [height_bound_prod, map_prod] at wed_100
  rw [← wed_100, theta_level_value, ← h_loc_24550]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (theta_constant M (σ₀ s)).1 x
  rw [theta_coordinate_apply, hx1, one_mul]

theorem WeightedGenerators.ideal_membership_of_rank_reindex (hN2 : dedekind_fiber.regular_element_in_span_mod_principal) (h_loc_1568 : rank_parameter_condition g M)
    (P : WeightedGenerators g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, derivation_index_compatibility σ → ∀ x : P.ring,
        (x : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : Der_100 g 2 → Der_100 g M) (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ),
      derivation_index_compatibility σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) ∧ (rank_reindex_matrix M σ₀).1 ≠ 0 ∧
      polynomial_index_of_multiplicities M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
        (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1 ∈ P.ring := fun σ => by
    rw [← P.standard_monomial_eval_of_rank σ]
    exact P.aeval_standard_monomial_mem _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.standard_monomial, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, h_ne_zero_819, h₀⟩ := exists_compatible_nonzero_rank_index (M := M) h_loc_1568
  have h_mem_1184 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_le_4882 : χ ⟨σ₀, h_ne_zero_819⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, h_le_6571, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, h_ne_zero_819⟩) (h_mem_1184 _) h_le_4882
  obtain ⟨x, hxV, hx0, hxF⟩ := exists_nonzero_avoiding_finite_submodules (Submodule.span ℚ (Set.range χ)) F
    (fun h => h_le_4882 ((Submodule.mem_bot ℚ).mp (h ▸ h_mem_1184 _))) h_le_6571
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have analytic_polynomial_condition_of_special_linear : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (Der_100 g 2 → Der_100 g M) → ℤ := fun σ =>
    if h : derivation_index_compatibility σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have h_mem_256 : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff analytic_polynomial_condition_of_special_linear).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero analytic_polynomial_condition_of_special_linear hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : relative_polynomial g) = ∑ i, ((m i : ℤ) : relative_polynomial g) *
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M i.1).1 := by
    have hc : (c : relative_polynomial g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) = ∑ i, ((m i : ℤ) : relative_polynomial g) *
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M i.1).1 := by
    rw [polynomial_index_of_multiplicities, map_sum, ← Fintype.sum_subtype_add_sum_subtype derivation_index_compatibility]
    have hz : ∀ i : {σ // ¬ derivation_index_compatibility σ},
        algebraMap (polynomial_index_space_1 g) (relative_polynomial g) ((n₂ i.1 : polynomial_index_space_1 g) * (rank_reindex_matrix M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have h_loc_15730 : (c : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, h_ne_zero_819, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [h_loc_15730, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, h_ne_zero_819⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans h_loc_15730.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c h_mem_256 hcF)

end w_arith.AbelianHeights_1
