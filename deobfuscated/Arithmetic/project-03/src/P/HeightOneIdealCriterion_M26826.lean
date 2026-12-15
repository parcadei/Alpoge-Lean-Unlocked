module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_sub_ge_trans {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ valuation_pow_degree_le_of_total_degree_le q (x - y)) (h₂ : n ≤ valuation_pow_degree_le_of_total_degree_le q (y - z)) : n ≤ valuation_pow_degree_le_of_total_degree_le q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have h_ne_zero_299 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have wed_100 : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold valuation_pow_degree_le_of_total_degree_le at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (wed_100 _ h_ne_zero_299) (wed_100 _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (wed_100 _ h_ne_zero_299) (wed_100 _ hyz)).2 h
    omega

private lemma residue_factorization_subset {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ valuation_pow_degree_le_of_total_degree_le q (x - x') ∧ n q ≤ valuation_pow_degree_le_of_total_degree_le q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    exists_surjective_residue_map_1 P n x q ⊆ exists_surjective_residue_map_1 P n x' q := by
  unfold exists_surjective_residue_map_1
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (valuation_sub_ge_trans hyx hy (h q).1)
  · exact subset_rfl

private lemma residue_factorization_congr {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ valuation_pow_degree_le_of_total_degree_le q (x - x') ∧ n q ≤ valuation_pow_degree_le_of_total_degree_le q (x' - x)) : exists_surjective_residue_map_1 P n x = exists_surjective_residue_map_1 P n x' :=
  funext fun q => (residue_factorization_subset h q).antisymm (residue_factorization_subset (fun q => (h q).symm) q)

private lemma residue_factorization_pair_bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    exists_surjective_residue_map_1 P (fun q => -∑ p ∈ A ×ˢ A, |valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2)|) a =
      exists_surjective_residue_map_1 P (fun q => -∑ p ∈ A ×ˢ A, |valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2)|) a' := by
  refine residue_factorization_congr fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2)| ≤ valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma normalized_gap_basis_of_generators (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_arg_12807 : Setoid K) : (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).theta_value_entry_nonvanishing P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => h_arg_12807.iseqv.refl c⟩

theorem height_one_ideal_criterion : exists_rational_shadow_of_small_sum_product := by
  intro h_arg_11463 h_arg_4442 h_loc_10044 η κ R₀ K _ _ P A B C N h_arg_12807 hη h_le_3447 hκ h_loc_17468 hR₀ hA hB hC h_ne_zero_861 analytic_geometry hAN hBN h_le_1955 hP _
    h_loc_15062 h_le_5243 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, h_le_3117⟩ := h_arg_4442 h_arg_11463 (η / 70) κ R₀ K P A B C
    (RationalShadowApproximation.exists_nonzero_generators_with_one A (fun q => -∑ p ∈ A ×ˢ A, |valuation_pow_degree_le_of_total_degree_le q (p.1 - p.2)|) h_arg_12807) (by positivity) hκ h_loc_17468 hB hC hP
    (normalized_gap_basis_of_generators P A C hA _ h_arg_12807)
  by_contra hno
  push Not at hno
  exact h_loc_10044 h_arg_11463 η κ R₀ K P A B C N _ h_arg_12807 L hη h_le_3447 hκ h_loc_17468 hR₀ hA hB hC h_ne_zero_861 analytic_geometry hAN hBN h_le_1955 h_loc_15062 h_le_5243
    hstart hAB hAC (fun a ha a' ha' => residue_factorization_pair_bound P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover h_le_3117

end Corollaries_1.SumProduct_1
