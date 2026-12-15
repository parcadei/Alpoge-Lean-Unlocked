import P.CardRootsLeNatDegree_M76412
import P.FiniteNonprimitiveScalars_M03997
import P.DerivationEstimateOfSquarefree_M09587
import P.ValuationExtensionOfIndependent_M57891
import P.ValuationAevalMapLeOne_M67399
import P.HouseCoeZero_M28913

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D
private theorem FixedPairDecomposition.iterate_growth_exponent_unique {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (IterateGrowthBounds : FixedPairDecomposition Ω)
    {v : Place_1 Ω}
    {b b' : Alg_100} {e e' : ℕ} (h : IterateGrowthBounds.Over v b e) (h' : IterateGrowthBounds.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h_ne_zero_1195 : b = b' := by
    by_contra eva_108
    have h1 : v.1 (algebraMap Alg_100 Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm eva_108))
    have h2 : algebraMap Alg_100 Ω (b' - b) = (IterateGrowthBounds.t - algebraMap Alg_100 Ω b) - (IterateGrowthBounds.t - algebraMap Alg_100 Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (IterateGrowthBounds.t - algebraMap Alg_100 Ω b) (IterateGrowthBounds.t - algebraMap Alg_100 Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst h_ne_zero_1195
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem tower_height_condition_of_extension_bounds : tower_height_of_placewise_bounds := by
  classical
  unfold tower_height_of_placewise_bounds tower_height_condition
  intro h_loc_22416 h_le_986 hPK hU hN K _ _ δ Λ M i Ω _ _ IterateGrowthBounds y hg
  obtain ⟨exists_normalized_moment_derivative, h_lt_315⟩ := M.residue_degree_bounds i IterateGrowthBounds y hg
  have hδ : 1 ≤ δ := exists_normalized_moment_derivative.trans h_lt_315
  obtain ⟨hfin, hcard⟩ := M.finite_exceptional_locus_card_bound i IterateGrowthBounds y h_loc_22416 hU hg
  have h_loc_19714 : ∀ v : Place_1 Ω, ∃ e : ℕ, ∃ W : Submodule Alg_100 (Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100),
      v ∈ IterateGrowthBounds.derivation_estimate_of_squarefree → (∃ b, IterateGrowthBounds.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (IterateGrowthBounds.d (M.weighted_coordinate_set i IterateGrowthBounds y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases wed_100 : v ∈ IterateGrowthBounds.derivation_estimate_of_squarefree
    · obtain ⟨b, e, h_loc_8341, he⟩ := wed_100
      obtain ⟨W, hW, h_cont_42⟩ := M.exists_ramification_submodule i IterateGrowthBounds y h_loc_22416 h_le_986 hPK hU hg h_loc_8341 he
      exact ⟨e, W, fun _ => ⟨⟨b, h_loc_8341⟩, hW, h_cont_42⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h wed_100⟩
  choose upper_half_plane_twist WF hF using h_loc_19714
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have rat_norm_inv_two_le_one := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt rat_norm_inv_two_le_one] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt rat_norm_inv_two_le_one] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, h_le_3896⟩ := exists_power_vector_avoiding_subspaces (F := Alg_100) _ hε hfin.toFinset WF
    (fun v wed_100 => (hF v (hfin.mem_toFinset.mp wed_100)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.weighted_coordinate_set i IterateGrowthBounds y (fun p => (j : Alg_100) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have h_loc_24109 : w = IterateGrowthBounds.map_coefficients_of_algebra_compatibility (value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (C M.R)) δ (2 * δ ^ 4)
      (value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (linear_form_polynomial K δ j) /
        value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (C M.Δ)) := by
    simp only [hw, ProjectiveImageCriterion.weighted_coordinate_set, weighted_monomial_sum_expansion, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', h_arg_6056, h_loc_12833⟩ := hN K δ Λ _ M i Ω IterateGrowthBounds y (linear_form_polynomial K δ j) hg (sized_linear_form_polynomial δ j)
  dsimp only at h_loc_12833
  have h_loc_23565 := h_loc_24109.trans h_loc_12833
  have h_loc_14257 : IsIntegral (Algebra.adjoin Alg_100 {IterateGrowthBounds.t}) w := by
    rw [h_loc_24109]
    exact M.algebraic_coefficient_compatibility i IterateGrowthBounds y h_loc_22416 hPK hN hg (sized_linear_form_polynomial δ j)
  have h_loc_2761 := M.integral_and_dominant_of_flat_pullback i IterateGrowthBounds y hg
  have := IterateGrowthBounds.finite
  obtain ⟨h_loc_12950, h_le_4450⟩ := finite_nonprimitive_scalars (k := Alg_100) IterateGrowthBounds.t y w hg.2.1
  have exists_weighted_homogeneous_monic_relation : finrank Alg_100⟮IterateGrowthBounds.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left h_lt_315 2
  have h_subset_80 : ∀ v ∈ IterateGrowthBounds.derivation_estimate_of_squarefree,
      {c : Alg_100 | v.1 (IterateGrowthBounds.d w + c • IterateGrowthBounds.d y) < exp (upper_half_plane_twist v - 1 : ℤ)}.Subsingleton := fun v wed_100 =>
    subsingleton_valuation_drop v _ _ _
      ((hF v wed_100).2.2 _ (h_le_3896 v (hfin.mem_toFinset.mpr wed_100)))
  let bind_map_algebra_map : Place_1 Ω → Finset Alg_100 := fun v =>
    if h : {c : Alg_100 | v.1 (IterateGrowthBounds.d w + c • IterateGrowthBounds.d y) < exp (upper_half_plane_twist v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (bind_map_algebra_map v).card ≤ 1 := by
    intro v wed_100
    have hs := h_subset_80 v (hfin.mem_toFinset.mp wed_100)
    simp only [bind_map_algebra_map, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set reduction_of_canonical_height_hypotheses := h_loc_12950.toFinset ∪ hfin.toFinset.biUnion bind_map_algebra_map with h_loc_9509
  have h_le_4929 : reduction_of_canonical_height_hypotheses.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ h_loc_12950]
      exact h_le_4450.trans exists_weighted_homogeneous_monic_relation
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : reduction_of_canonical_height_hypotheses.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : Alg_100)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, h_arg_8334, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, h_loc_16502, rfl⟩ := Finset.mem_image.mp h_arg_8334
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_loc_16502)
  have h_loc_21733 : Alg_100⟮IterateGrowthBounds.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (h_loc_12950.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have h_loc_13642 : ∀ v ∈ IterateGrowthBounds.derivation_estimate_of_squarefree, ¬ v.1 (IterateGrowthBounds.d w + (c : Alg_100) • IterateGrowthBounds.d y) < exp (upper_half_plane_twist v - 1 : ℤ) := by
    intro v wed_100 h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr wed_100, ?_⟩))
    simp only [bind_map_algebra_map, (h_subset_80 v wed_100).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, mem_bot_of_is_algebraic⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((mem_bot_of_is_algebraic 0).2 0)
  have h_loc_14908 := sized_perturbed_polynomial c hδ h_arg_6056 M.sized.2.2.1
  have hD : value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (C M.Δ) =
        aeval IterateGrowthBounds.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [value_1, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp IterateGrowthBounds.transcendental _ h0))
  have h_exists_177 : value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y A' +
        (c : Ω) * y * value_1 ((algebraMap Alg_100 Ω).comp i) IterateGrowthBounds.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [value_1, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold Sized_1 at h_loc_14908 ⊢
    exact ⟨h_loc_14908.1, fun k => ⟨(h_loc_14908.2 k).1, fun l =>
      ((h_loc_14908.2 k).2 l).trans (polynomial_log_estimate_1 hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [h_exists_177, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← h_loc_23565]
  have hsint : IsIntegral (Algebra.adjoin Alg_100 {IterateGrowthBounds.t}) (w + (c : Ω) * y) :=
    h_loc_14257.add ((isIntegral_natCast c).mul h_loc_2761)
  refine ⟨hsint, h_loc_21733, ?_⟩
  intro v b e wed_100 he
  have h_loc_306 : v ∈ IterateGrowthBounds.derivation_estimate_of_squarefree := ⟨b, e, wed_100, he⟩
  obtain ⟨⟨b', hv'⟩, -, h_loc_3366⟩ := hF v h_loc_306
  have heq : upper_half_plane_twist v = e := FixedPairDecomposition.iterate_growth_exponent_unique IterateGrowthBounds hv' wed_100
  have hds : IterateGrowthBounds.d (w + (c : Ω) * y) = IterateGrowthBounds.d w + (c : Alg_100) • IterateGrowthBounds.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap Alg_100 Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have has_independent_restrictions := h_loc_13642 v h_loc_306
  rw [heq, not_lt, ← hds] at has_independent_restrictions
  refine le_antisymm ?_ has_independent_restrictions
  refine IterateGrowthBounds.valuation_derivative_le_ramification h_le_986 wed_100 (IterateGrowthBounds.valuation_le_one_of_is_integral_of_bounded ?_ hsint)
  have ht : IterateGrowthBounds.t = (IterateGrowthBounds.t - algebraMap Alg_100 Ω b) + algebraMap Alg_100 Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [wed_100.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end ExplicitBounds_1.NumberFieldPlaces_1
