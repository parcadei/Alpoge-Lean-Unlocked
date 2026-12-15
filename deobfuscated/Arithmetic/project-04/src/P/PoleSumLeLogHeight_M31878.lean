module
public import P.OnePointOrderMul_M68758

@[expose] public section

namespace normalized_j_radical_bound

open NumberField IsDedekindDomain Real Height

variable {F : Type} [Field F] [NumberField F]

private lemma finite_place_order_one (v : HeightOneSpectrum (𝓞 F)) : finite_place_order v (1 : F) = 0 := by
  simp [finite_place_order]

private lemma finite_place_order_inv {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    finite_place_order v x⁻¹ = -finite_place_order v x := by
  have h := one_point_order_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, finite_place_order_one] at h
  omega

private lemma log_pos_zpow {N : ℝ} (hN : 1 < N) (k : ℤ) :
    ((max k 0 : ℤ) : ℝ) * log N = log⁺ (N ^ k) := by
  have hl : 0 < log N := log_pos hN
  rw [show log⁺ (N ^ k) = max 0 (log (N ^ k)) from rfl, log_zpow]
  push_cast
  rw [max_mul_of_nonneg _ _ hl.le, zero_mul, max_comm]

private lemma finite_sum_log_pos_le_finsum {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, log⁺ (FinitePlace.mk v x) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w x) := by
  classical
  have hfin : (Function.support fun w : FinitePlace F ↦ log⁺ (w x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, posLog_one])
  rw [← Finset.sum_image (f := fun w : FinitePlace F ↦ log⁺ (w x))
      (fun a _ b _ h ↦ FinitePlace.mk_eq_iff.mp h),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ s.image FinitePlace.mk)
      (fun w hw ↦ by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Or.inl hw)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ posLog_nonneg

theorem pole_sum_le_log_height {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (-finite_place_order v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h_loc_5629 : ∀ v ∈ s, ((max (-finite_place_order v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log⁺ (FinitePlace.mk v x) := by
    intro v _
    rw [finite_place_eq_norm_pow_neg_order v hx, log_pos_zpow]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.sum_congr rfl h_loc_5629, NumberField.logHeight₁_eq]
  refine (finite_sum_log_pos_le_finsum hx s).trans (le_add_of_nonneg_left ?_)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

theorem zero_sum_le_log_height {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (finite_place_order v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h := pole_sum_le_log_height (inv_ne_zero hx) s
  simp only [finite_place_order_inv hx, neg_neg, logHeight₁_inv] at h
  exact h

end normalized_j_radical_bound
