module

public import P.TripleIndices_M38574
public import P.NatDegreeHeckePolynomial_M15246
public import P.SumHeckeHeightLe_M09446

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane ModularForm

theorem modular_discriminant_eq_upper_half_plane_value : modular_discriminant = upper_half_plane_value_2 := rfl

theorem triple_indices_eq_hecke_representatives {m : ℕ} (hm : 0 < m) :
    triple_indices m = PolynomialMinor.hecke_representatives m := by
  ext x
  rw [PolynomialMinor.mem_hecke_representatives_iff]
  simp only [triple_indices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem exists_hecke_point_family {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ triple_indices m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ PolynomialMinor.hecke_representatives m, pt x = PolynomialMinor.hecke_action x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [PolynomialMinor.coe_hecke_action hx, exists_ad_nilpotent_eigenvector_of_row_pairings x (by rwa [triple_indices_eq_hecke_representatives hm])]

theorem prime_polynomial_estimate_16 : finite_place_height_condition := by
  intro l hl
  refine ⟨PolynomialMinor.hecke_auxiliary_polynomial l,
    PolynomialMinor.nat_degree_hecke_polynomial hl,
    PolynomialMinor.leading_coeff_hecke_diagonal hl,
    PolynomialMinor.hecke_diagonal_mod_prime hl, ?_⟩
  intro τ pt exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [triple_indices_eq_hecke_representatives hl.pos, modular_discriminant_eq_upper_half_plane_value, PolynomialMinor.hecke_product_property]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [exists_hecke_point_family hl.pos exists_ad_nilpotent_eigenvector_of_row_pairings x hx]

theorem integer_polynomial_log_estimate : different_ideal_condition_7 := by
  intro m hm hsq
  refine ⟨PolynomialMinor.hecke_auxiliary_polynomial m,
    PolynomialMinor.leading_coeff_unit_of_nonsquare hm hsq, ?_⟩
  intro τ pt exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [triple_indices_eq_hecke_representatives hm, modular_discriminant_eq_upper_half_plane_value, PolynomialMinor.hecke_product_property]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [exists_hecke_point_family hm exists_ad_nilpotent_eigenvector_of_row_pairings x hx]

theorem integral_matrix_property_1 : marked_residue_condition_1 :=
  fun A hA τ hτ ↦ PolynomialMinor.modular_value_integral_of_fixed_point A hA τ hτ

theorem real_logarithmic_bound : prime_decomposition_condition_4 := by
  intro m hm τ hτ hτ2 pt exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [triple_indices_eq_hecke_representatives hm]
  calc ∑ x ∈ PolynomialMinor.hecke_representatives m, Corollaries_1.modular_height_1 (pt x)
      = ∑ x ∈ PolynomialMinor.hecke_representatives m,
          PolynomialMinor.modular_height_1 (PolynomialMinor.hecke_action x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [exists_hecke_point_family hm exists_ad_nilpotent_eigenvector_of_row_pairings x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        PolynomialMinor.sum_hecke_height_le hm hτ hτ2

end Corollaries_1
