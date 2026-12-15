module
public import P.AevalQuotientVariables_M55056

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial TrivSqZeroExt

namespace polynomial_derivation_rank_condition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L]

theorem aeval_smul_of_is_homogeneous {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at exists_weighted_homogeneous_monic_relation
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem aeval_dual_numbers {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem base_change_compatibility_smul {P : T.WittCoordinateLift L} {x : Fin (r + 1) → L} (h : T.BaseChangeCompatibility P x) {u : L} (hu : u ≠ 0) : T.BaseChangeCompatibility P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem base_change_of_etale_solution {P : T.WittCoordinateLift L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.EtaleSolution P j v) : T.BaseChangeCompatibility P v := by
  simpa using polynomial_identity_condition_6.base_change_of_smul_etale_solution T h one_ne_zero

theorem exists_nonzero_smul_eq {P : T.WittCoordinateLift L} {x y : Fin (r + 1) → L} (hx : T.BaseChangeCompatibility P x) (hy : T.BaseChangeCompatibility P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, h_loc_21592⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.integral_scheme_condition_1 h_loc_21592 hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem compatible_projective_coordinates {P Q : T.WittCoordinateLift L} {x : Fin (r + 1) → L} (hP : T.BaseChangeCompatibility P x) (hQ : T.BaseChangeCompatibility Q x) : P = Q := by
  obtain ⟨j, hj, h_loc_21592⟩ := hP
  exact T.ext h_loc_21592 (polynomial_identity_condition_6.normalized_point_etale_solution T hQ (T.smooth_coordinates_of_affine_open h_loc_21592) hj)

variable {ω : HomogeneousCoefficientSystem ρ}

theorem cone_condition_of_prime_windows (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.WittCoordinateLift L) :
    ∃ (P' : ω.FieldValuedPoint L) (x : Fin (r + 1) → L), P'.BaseChangeCompatibility x ∧ T.BaseChangeCompatibility P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.etale_solution_reindex_iff hx
  obtain ⟨P', hP'⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', base_change_of_etale_solution T hx⟩

def toFieldValuedPoint (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.WittCoordinateLift L) : ω.FieldValuedPoint L :=
  (cone_condition_of_prime_windows T hρ hΛ P).choose

theorem base_change_compatibility_iff (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.WittCoordinateLift L) (x : Fin (r + 1) → L) :
    (toFieldValuedPoint T hρ hΛ P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x := by
  obtain ⟨x₀, h1, h2⟩ := (cone_condition_of_prime_windows T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h1 h
    exact base_change_compatibility_smul T h2 hu
  · obtain ⟨u, hu, rfl⟩ := exists_nonzero_smul_eq T h2 h
    exact h1.smul hu

theorem bijective_of_empty_smooth_coordinates (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) :
    Function.Bijective (toFieldValuedPoint (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (cone_condition_of_prime_windows T hρ hΛ P).choose_spec
    have h3 : (toFieldValuedPoint T hρ hΛ Q).BaseChangeCompatibility x := hPQ ▸ h1
    exact compatible_projective_coordinates T h2 ((base_change_compatibility_iff T hρ hΛ Q x).mp h3)
  · have hrep := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.local_factor_congruence
    have hj' : P'.1.rep j ≠ 0 := hj
    have wed_100 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.exists_etale_solution (hT j) (by simp [hj']) (wed_100.polynomial_window_estimate hρ)
    refine ⟨P, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext ((base_change_compatibility_iff T hρ hΛ P _).mpr (base_change_of_etale_solution T hP)) wed_100⟩

def field_valued_point_equiv (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) : T.WittCoordinateLift L ≃ ω.FieldValuedPoint L :=
  Equiv.ofBijective _ (bijective_of_empty_smooth_coordinates T hρ hΛ hT)

theorem valued_point_base_change_iff (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (P : T.WittCoordinateLift L)
    (x : Fin (r + 1) → L) : (field_valued_point_equiv T hρ hΛ hT P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x :=
  base_change_compatibility_iff T hρ hΛ P x

end polynomial_derivation_rank_condition
end Corollaries_1.LogCotangent_1
