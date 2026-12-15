module

public import P.HeckeProductProperty_M33975
public import P.ExistsFourierExpansionHeckeDifferenceP_M37007
public import P.HasSumPowerSeriesEval_M46680
public import P.PrimeDvdOfMemOneSubZetaSpan_M44612
public import P.ExistsPolynomialWithCoeffsInIdeal_M80859
public import P.TenVariableDegreeInduction_M52973

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

variable {l : ℕ}

theorem nat_degree_hecke_polynomial (hl : l.Prime) :
    (hecke_auxiliary_polynomial l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := exists_fourier_expansion_hecke_difference_prod hl
  obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := nat_degree_le_and_coeff_eq_of_fourier
    (P := (hecke_auxiliary_polynomial l).map (Int.castRingHom ℂ))
    (fun τ ↦ (hecke_product_property l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm exists_weighted_homogeneous_monic_relation (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem leading_coeff_hecke_diagonal (hl : l.Prime) :
    (hecke_auxiliary_polynomial l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := exists_fourier_expansion_hecke_difference_prod hl
  obtain ⟨-, hcoeff⟩ := nat_degree_le_and_coeff_eq_of_fourier
    (P := (hecke_auxiliary_polynomial l).map (Int.castRingHom ℂ))
    (fun τ ↦ (hecke_product_property l τ).symm) he
  rw [Polynomial.leadingCoeff, nat_degree_hecke_polynomial hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem hecke_diagonal_mod_prime (hl : l.Prime) :
    (hecke_auxiliary_polynomial l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := has_fourier_expansion_hecke_product hl
  set E : ℤ[X] := hecke_auxiliary_polynomial l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))) +
      (upper_half_plane_value_2 τ ^ l - upper_half_plane_value_2 τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) := by
    intro τ
    rw [← hecke_product_property]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))) +
        (upper_half_plane_value_2 τ ^ l - upper_half_plane_value_2 τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))) +
        (upper_half_plane_value_2 τ ^ l - upper_half_plane_value_2 τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, modular_value_smul]
  have hd := ModularForm.has_fourier_expansion_1.ten_variable_degree_induction hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, h_mem_2304, hP⟩ := exists_polynomial_with_coeffs_in_ideal (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have h_ne_zero_828 : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    polynomial_ext_upper_half_plane fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply prime_dvd_of_mem_one_sub_zeta_span hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) h_ne_zero_828
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact h_mem_2304 n
  have house_zero_2 : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (hecke_auxiliary_polynomial l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using house_zero_2
  exact eq_neg_of_add_eq_zero_left hsum

end PolynomialMinor
