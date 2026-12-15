module

public import P.NatDegreeUpperHalfPlanePolynomial_M28899
public import P.ExistsFourierExpansionHeckeTranslate_M84084
public import P.ExistsPolynomialWithCoeffsInIdeal_M80859
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

theorem modular_polynomial_coeff_integral_expression (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (upper_half_plane_polynomial m τ).coeff k = P.eval (upper_half_plane_value_2 τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [upper_half_plane_polynomial, hecke_representatives]
  have height_bound_prod : ∀ τ, upper_half_plane_polynomial m τ =
      ((Finset.univ.val.map fun x : hecke_representatives m ↦ upper_half_plane_value_2 (hecke_action x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, upper_half_plane_polynomial, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : hecke_representatives m ↦
      upper_half_plane_value_2 (hecke_action x τ)) = (hecke_representatives m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (hecke_representatives m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, height_bound_prod]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : hecke_representatives m ↦ exists_fourier_expansion_hecke_translate x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (hecke_representatives m), ∀ (i : hecke_representatives m) τ,
      upper_half_plane_value_2 (hecke_action i (γ • τ)) = upper_half_plane_value_2 (hecke_action (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := hecke_action_equivariant_up_to_perm m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, modular_value_smul]⟩
  obtain ⟨Q, -, -, hQ⟩ := fourier_ideal_of_permuted_family (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := hecke_representatives m) (F := fun x τ ↦ upper_half_plane_value_2 (hecke_action x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((hecke_representatives m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((hecke_representatives m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [height_bound_prod, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end PolynomialMinor
