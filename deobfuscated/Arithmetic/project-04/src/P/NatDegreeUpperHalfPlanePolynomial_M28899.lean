module

public import P.UpperHalfPlanePolynomial_M47839
public import P.MemHeckeRepresentativesIff_M82155
public import P.HeckeActionEquivariantUpToPerm_M98120
public import P.ModularValueSmul_M13490

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

theorem upper_half_plane_polynomial_monic (m : ℕ) (τ : ℍ) : (upper_half_plane_polynomial m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem nat_degree_upper_half_plane_polynomial (m : ℕ) (τ : ℍ) :
    (upper_half_plane_polynomial m τ).natDegree = (hecke_representatives m).card := by
  rw [upper_half_plane_polynomial, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem upper_half_plane_polynomial_invariant (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    upper_half_plane_polynomial m (γ • τ) = upper_half_plane_polynomial m τ := by
  obtain ⟨e, he⟩ := hecke_action_equivariant_up_to_perm m γ
  rw [upper_half_plane_polynomial, upper_half_plane_polynomial, ← Finset.prod_coe_sort (hecke_representatives m),
    ← Finset.prod_coe_sort (hecke_representatives m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, modular_value_smul]

end PolynomialMinor
