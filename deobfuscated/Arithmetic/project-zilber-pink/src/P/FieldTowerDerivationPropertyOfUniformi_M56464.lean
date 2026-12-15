import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open MvPolynomial Filter Topology LinearApproximation

namespace D

theorem field_tower_derivation_property_of_uniformity {X : Type} [MetricSpace X] (P : Finset X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < dist p q := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < dist p q := by
    refine (eventually_all_finset P).2 fun p _ => (eventually_all_finset P).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · have h1 : (0 : ℝ) < dist p q / 2 := half_pos (dist_pos.2 hpq)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with δ hδ _
      have : δ < dist p q / 2 := hδ
      linarith
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

end D

theorem finite_bound_of_torsion_mem (al : LinearApproximation.alg_of_size_of_invariant_siegel_quot) (weierstrass_invariants_and_torsion_mem : LinearApproximation.independent_multiples_small_span_bound) : piecewise_vanishing_card_bound := by
  classical
  intro c K ι _ _ S L g Λ T P hD p' hp' h0
  obtain ⟨ok, hg, -, -, hP⟩ := hD
  obtain ⟨h_arg_11322, -, exists_injective_aeval_in_adjoin, up, -, -⟩ := K.out ok
  let q : MvPolynomial ι ℝ := ∑ l ∈ Λ, (X l - C (p' l)) ^ 2
  have hq : q.totalDegree ≤ S + S := totalDegree_finsetSum_le fun l _ =>
    (totalDegree_pow _ _).trans (by
      have := totalDegree_sub_C_le (X l : MvPolynomial ι ℝ) (p' l)
      rw [totalDegree_X] at this
      omega)
  let G : Mie_100 ι := g * g + fun x => eval x q
  have hG : G ∈ W L ^ (S + S) :=
    add_mem (by rw [pow_add]; exact Submodule.mul_mem_mul hg hg) ((al.1 ι L S (S + S)).2.2.2.2.1 q hq)
  have h_loc_16674 : ∀ x, G x = g x * g x + ∑ l ∈ Λ, (x l - p' l) ^ 2 := fun x => by simp [G, q]
  have power_growth_estimate_of_le_pow : ∀ x : ι → ℝ, 0 ≤ ∑ l ∈ Λ, (x l - p' l) ^ 2 := fun x =>
    Finset.sum_nonneg fun l _ => sq_nonneg _
  obtain ⟨cont_diff_at_smul_fderiv_apply, hpd⟩ := ((al.1 ι L S (S + S)).2.2.2.2.2.2.2 exists_injective_aeval_in_adjoin).1 G hG
  have hinj : Set.InjOn (fun p => Λ.piecewise p' p) (P : Set (ι → ℝ)) := fun p hp r hr h =>
    ((hP p hp).2.2 r hr).2 fun i hi => by
      have := congrFun h i
      simpa [Finset.piecewise_eq_of_notMem _ _ _ hi] using this
  rw [← Finset.card_image_of_injOn hinj]
  obtain ⟨δ, δ0, hδ⟩ := D.field_tower_derivation_property_of_uniformity (P.image fun p => Λ.piecewise p' p)
  obtain ⟨cc, pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := weierstrass_invariants_and_torsion_mem ι G ∅ (P.image fun p => Λ.piecewise p' p) δ cont_diff_at_smul_fderiv_apply
    (fun x => by rw [h_loc_16674]; exact add_nonneg (mul_self_nonneg _) (power_growth_estimate_of_le_pow x)) δ0 (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      refine ⟨?_, ?_⟩
      · rw [h_loc_16674, h0 p hp, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun l hl => by simp [Finset.piecewise_eq_of_mem _ _ _ hl]
      · filter_upwards [((hP p hp).2.2 p' hp').1 (h0 p hp)
          fun l => Polynomial.X - Polynomial.C (Polynomial.C (p' l))] with x hx h1 _
        rw [h_loc_16674] at h1
        have h2 : g x * g x = 0 := by linarith [mul_self_nonneg (g x), power_growth_estimate_of_le_pow x]
        have h3 : ∑ l ∈ Λ, (x l - p' l) ^ 2 = 0 := by linarith
        have h4 : ∀ l ∈ Λ, x l = p' l := fun l hl => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h3 l hl))
        have h5 := hx (mul_self_eq_zero.1 h2) ⟨0, fun l hl =>
          ⟨((Polynomial.monic_X_sub_C _).map _).ne_zero, by simp [h4 l hl]⟩⟩
        funext i
        by_cases hi : i ∈ Λ
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi, h4 i hi]
        · exact h5 i hi)
  generalize (P.image fun p => Λ.piecewise p' p) = scaled_corrections_mem_valuation_subring at hδ exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_inj_109 : Set.InjOn pt (scaled_corrections_mem_valuation_subring : Set (ι → ℝ)) := fun p hp r hr h => by
    by_contra eva_108
    have h1 := hδ p hp r hr eva_108
    have h2 := (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).1
    have h3 := (exists_ad_nilpotent_eigenvector_of_row_pairings r hr).1
    rw [← h] at h3
    linarith [dist_triangle_left p r (pt p)]
  rw [← Finset.card_image_of_injOn h_inj_109]
  have abv_100 := (K.out (up (S + S + S) (by omega))).2.2.2.2.2
    (fun i x => if i ∈ (∅ : Finset ι) then x i else deriv_eval_eq_sum_linear_coeff_mul_deriv i G x - cc i) (scaled_corrections_mem_valuation_subring.image pt) (fun i => by
      have h7 := sub_mem (hpd i) ((al.1 ι L S (S + S + S)).2.2.2.2.1 (C (cc i)) (by simp))
      convert h7 using 1
      funext x
      simp) (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨fun i => by simp [(exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.1 i (Finset.notMem_empty i)], (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.2⟩)
  refine abv_100.trans ?_
  rw [← (al.2.2 c 1 S S).1]
  refine (al.2.2 c c _ _).2.1 le_rfl (le_trans ?_ ((al.2.2 0 0 S S).2.2 h_arg_11322))
  have h_loc_9582 : 16 ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left h_arg_11322 3
  calc S + S + S ≤ 16 ^ 3 * S := by omega
    _ ≤ S ^ 3 * S := Nat.mul_le_mul_right S h_loc_9582
    _ = S ^ 4 := by ring

end AnalyticFieldExtensions_2
