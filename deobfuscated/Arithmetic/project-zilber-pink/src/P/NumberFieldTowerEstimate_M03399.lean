import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.InertiaEqBot_M46765

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem number_field_tower_estimate {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ ideal_galois_condition K L p →
        ¬ ideal_galois_condition K L' p := by
  classical
  have h_ne_zero_368 : Q ≠ 0 := hQ.ne_zero
  have h_lt_421 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨h_ne_zero_368⟩
  obtain ⟨f, h_loc_11607, h_arg_8220⟩ := IsGalois.is_separable_splitting_field K L
  have eq_zero_of_rat_mul_integral : f ≠ 0 := h_loc_11607.ne_zero
  have log_height_linear_family : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) eq_zero_of_rat_mul_integral log_height_linear_family
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have h_loc_22745 : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr h_ne_zero_368⟩
  have h_loc_18939 : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := h_loc_18939.exists_eval_eq_zero (degree_cyclotomic_pos Q L' h_lt_421).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have h_loc_9240 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g h_mem_2490 h_le_2658
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => h_mem_2490 r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, h_le_2658]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h_loc_22745,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g h_mem_2490 h_loc_20597
    exact h_loc_9240 g h_mem_2490 (congrArg Subtype.val h_loc_20597)
  · intro P h_loc_1119 hQP h_arg_11180 h_loc_2301
    obtain ⟨P', h_arg_13294, h_arg_3974, eva_108⟩ := h_loc_2301
    apply eva_108
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := h_arg_13294
    have h_loc_21908 : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact h_arg_3974
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := inertia_eq_bot_1 h_arg_11180 (P'.under (𝓞 L)) h_loc_21908
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have h_mem_2490 : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply h_loc_9240 g h_mem_2490
    set ζ : 𝓞 L' := hμ.toInteger with h_arg_9354
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have h_loc_20597 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have h_loc_10170 : ζ ^ Q = 1 := hζ.pow_eq_one
    have h_loc_18821 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', h_loc_10170, smul_one]
    have bounded_field_representation_one : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_loc_10170]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with h_loc_3343
    have h_loc_18834 : ν ^ Q = 1 := by
      rw [h_loc_3343, mul_pow, h_loc_18821, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_loc_10170, one_pow]
    have h_loc_14326 : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [bounded_field_representation_one, one_mul]
        _ = ζ * ν := by rw [h_loc_3343]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h_loc_18834) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h_loc_14326
      · exact h
    have h_mem_1778 : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [h_loc_3343]
        linear_combination (-1 : 𝓞 L') * bounded_field_representation_one
      rw [this]
      exact P'.mul_mem_left _ h_loc_20597
    have height_bound_prod : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have h_loc_22153 : (Q : 𝓞 L') ∈ P' := by
      rw [height_bound_prod]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots h_lt_421).2 hν)) h_mem_1778
    apply hQP
    rw [← h_arg_3974]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact h_loc_22153

end

end two_operator_vanishing_principle

end Deduction_1
