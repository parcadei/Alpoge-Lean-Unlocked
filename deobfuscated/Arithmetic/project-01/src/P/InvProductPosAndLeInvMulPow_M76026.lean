import P.AnalyticLocalSection_M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties_1

namespace PolynomialEvaluation_12
variable {N : ℕ} {L : Type} [Field L]
theorem comp {a : is_polynomial_map N L} {i : ℕ} (ha : a.IsHomogeneous i) (j : ℕ) (b : is_polynomial_map N L) : homogeneousComponent (i + j) (a * b) = a * homogeneousComponent j b := by
  rw [← sum_homogeneousComponent b, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [homogeneousComponent_of_mem (ha.mul (homogeneousComponent_isHomogeneous m b)), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous m b)]
  simp
theorem inv_product_pos_and_le_inv_mul_pow {J : Ideal (is_polynomial_map N L)} (h : ∀ i, ∃ e : ℕ, X i ^ e ∈ J) {l : is_polynomial_map N L} (hl : l.IsHomogeneous 1) : ∃ n : ℕ, l ^ n ∈ J := by
  have : ∑ i, X i * pderiv i l ∈ J.radical := sum_mem fun i _ => Ideal.mul_mem_right _ _ (h i)
  rwa [hl.sum_X_mul_pderiv, one_smul] at this
end PolynomialEvaluation_12

theorem field_ideal_criterion : analytic_family_hypothesis := by
  intro N e₀ L _ I l l' hl hl' hI H
  have s : ∀ k ≥ e₀, ∀ f : is_polynomial_map N L, f.IsHomogeneous k → IsSaturated_1 I f → f ∈ I := fun k hk f hf hs => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, l ^ n * f ∈ I := PolynomialEvaluation_12.inv_product_pos_and_le_inv_mul_pow (J := Submodule.comap (LinearMap.toSpanSingleton _ _ f) I) hs hl
    induction n with
    | zero => simpa using hn
    | succ n ih => exact ih ((H _ (by omega) _ ((hl.pow n).mul hf)).1 (by rwa [← mul_assoc, ← pow_succ']))
  refine fun k hk => ⟨s k hk, fun e g hg hc => ?_⟩
  have commute_ad : ∀ i, (X i ^ e : is_polynomial_map N L).IsHomogeneous e := fun i => isHomogeneous_X_pow i e
  obtain ⟨J, blo_104⟩ : ∃ J : Ideal (is_polynomial_map N L), ∀ h, h ∈ J ↔ ∃ a, ∀ i, h * g i - X i ^ e * a ∈ I :=
    ⟨⟨⟨⟨{h | ∃ a, ∀ i, h * g i - X i ^ e * a ∈ I}, fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun i => by convert I.add_mem (p i) (q i) using 1; ring⟩⟩, 0, fun i => by simp⟩,
      fun c h ⟨a, p⟩ => ⟨c * a, fun i => by convert I.mul_mem_left c (p i) using 1; rw [smul_eq_mul]; ring⟩⟩, fun _ => Iff.rfl⟩
  have hom : ∀ t (h : is_polynomial_map N L), h.IsHomogeneous t → h ∈ J → ∃ a : is_polynomial_map N L, a.IsHomogeneous (t + k) ∧ ∀ i, h * g i - X i ^ e * a ∈ I := fun t h hh m => by
    obtain ⟨a, p⟩ := (blo_104 h).1 m
    refine ⟨_, homogeneousComponent_isHomogeneous (t + k) a, fun i => ?_⟩
    have := hI _ (p i) (e + (t + k))
    rwa [map_sub, PolynomialEvaluation_12.comp (commute_ad i), homogeneousComponent_of_mem (hh.mul (hg i)), if_pos (add_left_comm _ _ _)] at this
  have step : ∀ t (h : is_polynomial_map N L), h.IsHomogeneous t → l * h ∈ J → l' * h ∈ J → h ∈ J := fun t h hh m m' => by
    obtain ⟨a, ha, p⟩ := hom _ _ (hl.mul hh) m
    obtain ⟨b, hb, q⟩ := hom _ _ (hl'.mul hh) m'
    have r := s _ (by omega) _ ((hl'.mul ha).sub (hl.mul hb)) fun i => ⟨e, by
      convert I.sub_mem (I.mul_mem_left l (q i)) (I.mul_mem_left l' (p i)) using 1; ring⟩
    obtain ⟨u, hu, v, wed_100, w⟩ := Submodule.mem_sup.1 ((H _ (by omega) a ha).2 (by
      rw [← sub_add_cancel (l' * a) (l * b)]
      exact Submodule.add_mem_sup r (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 wed_100
    have z := hI u hu (1 + (t + k))
    rw [eq_sub_of_add_eq w, map_sub, PolynomialEvaluation_12.comp hl, homogeneousComponent_of_mem ha, if_pos (add_assoc _ _ _).symm] at z
    refine (blo_104 h).2 ⟨homogeneousComponent (t + k) c, fun i => (H (t + (e + k)) (by omega) _ ((hh.mul (hg i)).sub
      (add_left_comm e t k ▸ (commute_ad i).mul (homogeneousComponent_isHomogeneous (t + k) c)))).1 ?_⟩
    convert I.add_mem (p i) (I.mul_mem_left (X i ^ e) z) using 1
    ring
  have h_le_8477 : ∀ i, ∃ e : ℕ, X i ^ e ∈ J := fun i => ⟨e, (blo_104 _).2 ⟨g i, fun j => s _ (by omega) _ (((commute_ad i).mul (hg j)).sub ((commute_ad j).mul (hg i))) (hc j i)⟩⟩
  obtain ⟨n, hn⟩ := PolynomialEvaluation_12.inv_product_pos_and_le_inv_mul_pow h_le_8477 hl
  obtain ⟨n', hn'⟩ := PolynomialEvaluation_12.inv_product_pos_and_le_inv_mul_pow h_le_8477 hl'
  have all : ∀ r p q, p + q + r = n + n' → l ^ p * l' ^ q ∈ J := fun r => by
    induction r with
    | zero =>
      intro p q h
      rcases le_or_gt n p with a | a
      · exact J.mul_mem_right _ (J.pow_mem_of_pow_mem hn a)
      · exact J.mul_mem_left _ (J.pow_mem_of_pow_mem hn' (by omega))
    | succ r ih =>
      intro p q h
      exact step _ _ ((hl.pow p).mul (hl'.pow q)) (by convert ih (p + 1) q (by omega) using 1; ring) (by convert ih p (q + 1) (by omega) using 1; ring)
  obtain ⟨f, hf, p⟩ := hom 0 1 (isHomogeneous_one _ _) (by simpa using all (n + n') 0 0 (by omega))
  exact ⟨f, zero_add k ▸ hf, fun i _ => ⟨0, by simpa using p i⟩⟩

end ProjectiveVarieties_1
