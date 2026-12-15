module
public import P.IntermediateNumberFieldCondition_M46962

public section

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

open NumberField Module
open scoped nonZeroDivisors

namespace InfinitePlaceSeminorms

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]
  (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K)

private lemma infinite_place_seminorm_zero : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma seminorm_neg (s : E) : N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one, one_mul] at h

private lemma infinite_place_seminorm_nonneg (s : E) : 0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, infinite_place_seminorm_zero, seminorm_neg] at h
  linarith

private lemma norm_pos_of_ne_zero {s : E} (hs : s ≠ 0) : 0 < N.toFun w s := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K E, φ s ≠ 0 := by
    by_contra! h
    exact hs ((Module.forall_dual_apply_eq_zero_iff K s).1 h)
  obtain ⟨C, hC⟩ := N.bounded φ w
  refine (N.infinite_place_seminorm_nonneg w s).lt_of_ne fun h => ?_
  have hle := hC s
  rw [← h, mul_zero] at hle
  exact (w.pos_iff.2 hφ).not_ge hle

end InfinitePlaceSeminorms

theorem number_field_ideal_tests : discriminant_bounds_for_index_and_norms := by
  intro hR K _ _ E _ _ _ _ N M f lam I I₁ hf homogeneous_pred hI hI₁ hle stable_subspace_of_commuting_span
  set D : ℝ := ((discr K).natAbs : ℝ) with hD
  have h_loc_7229 : |(discr K : ℝ)| = D := by rw [hD, Nat.cast_natAbs, Int.cast_abs]
  have hpos : ∀ w, 0 < N.toFun w f := fun w => N.norm_pos_of_ne_zero w hf
  have hx : ∀ w, 1 ≤ lam / N.toFun w f := fun w => (one_le_div (hpos w)).2 (hle w)
  have h_loc_16157 : (I₁ : ℚ) ≠ 0 := left_ne_zero_of_mul_eq_one hI₁
  have h_loc_4050 : (1 : ℝ) ≤ I₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h_loc_16157)
  have hnorm : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = 1 / I₁ := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast hI₁
  have height_bound_prod : ∏ w, (lam / N.toFun w f / 2) ^ w.mult =
      (∏ w, (lam / N.toFun w f) ^ w.mult) / 2 ^ finrank ℚ K := by
    simp_rw [div_pow (lam / _), Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  have hlo_102 : ∏ w, (lam / N.toFun w f) ^ w.mult ≤ 2 ^ finrank ℚ K * √D / I₁ := by
    by_contra! h
    obtain ⟨a, ha, ha0, hlt⟩ := hR K I (fun w => lam / N.toFun w f / 2)
      (fun w => by have := hx w; positivity) (by
        rw [height_bound_prod, hnorm, h_loc_7229, lt_div_iff₀ (by positivity)]
        exact lt_of_eq_of_lt (by ring) h)
    obtain ⟨w, hw⟩ := stable_subspace_of_commuting_span _ ((hI a).1 ha) (smul_ne_zero ha0 hf)
    rw [N.smul] at hw
    have h2 := (lt_div_iff₀ (hpos w)).1 ((lt_div_iff₀ two_pos).1 (hlt w))
    linarith
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Int.natAbs_pos.2 (discr_ne_zero K))
  have h_loc_24654 : 2 ^ finrank ℚ K * √D ≤ 2 ^ finrank ℚ K * D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hD1)) (by positivity)
  have hsq : 2 ^ finrank ℚ K * √D / I₁ ≤ 2 ^ finrank ℚ K * D :=
    (div_le_self (by positivity) h_loc_4050).trans h_loc_24654
  constructor
  · have bounded_field_representation_one : 1 ≤ ∏ w, (lam / N.toFun w f) ^ w.mult :=
      Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hx w)
    have := bounded_field_representation_one.trans hlo_102
    rw [le_div_iff₀ (by positivity), one_mul] at this
    exact this.trans h_loc_24654
  · intro w
    have h_loc_6107 : (lam / N.toFun w f) ^ w.mult ≤ ∏ v, (lam / N.toFun v f) ^ v.mult := by
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w})
        (fun v _ => by have := hx v; positivity) fun v _ _ => one_le_pow₀ (hx v)
    have := ((le_self_pow₀ (hx w) InfinitePlace.mult_ne_zero).trans h_loc_6107).trans
      (hlo_102.trans hsq)
    rwa [div_le_iff₀ (hpos w)] at this

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
