module

public import P.ExistsEmbeddingTensorRetraction_M75720
public import P.CoeffTaylorSeries_M16265

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace FinitePolynomialIdentities

open Polynomial IntermediateFieldAdjoin_2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem tensor_retraction_mul (f g : generated_field_subalgebra Y) : exists_embedding_tensor_retraction Y (f * g) = auxiliary_difference_polynomial 𝓑 (exists_embedding_tensor_retraction Y f) (exists_embedding_tensor_retraction Y g) :=
  retraction_of_witness Y (by rw [← siegel_interpolation_relation, valuation_witness_retraction, valuation_witness_retraction]; rfl)

theorem point_add_x_coordinate (f g : generated_field_subalgebra Y) : exists_embedding_tensor_retraction Y (f + g) = exists_embedding_tensor_retraction Y f + exists_embedding_tensor_retraction Y g :=
  retraction_of_witness Y (by rw [weierstrass_operator_add, valuation_witness_retraction, valuation_witness_retraction]; rfl)

theorem generated_field_const_coordinates (c : P.L) :
    exists_embedding_tensor_retraction Y (algebraMap P.L (generated_field_subalgebra Y) c) = fun l => if l = 0 then C c else 0 :=
  retraction_of_witness Y (by rw [valuation_witness_const]; rfl)

def affine_point_eval : generated_field_subalgebra Y →ₐ[P.L] A where
  toFun f := exists_simultaneous_valuation_witness 𝓑 φ (exists_embedding_tensor_retraction Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (generated_field_subalgebra Y)), generated_field_const_coordinates, valuation_witness_const, map_one]
  map_mul' f g := by rw [tensor_retraction_mul, siegel_interpolation_relation]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (generated_field_subalgebra Y)), generated_field_const_coordinates, valuation_witness_const, map_zero]
  map_add' f g := by rw [point_add_x_coordinate, weierstrass_operator_add]
  commutes' c := by rw [generated_field_const_coordinates, valuation_witness_const]

theorem affine_eval_sum (a : Fin (𝓑.m + 1) → P.L[X]) (h : exists_simultaneous_valuation_witness 𝓑 Y.y a ∈ generated_field_subalgebra Y) :
    affine_point_eval Y φ ⟨_, h⟩ = exists_simultaneous_valuation_witness 𝓑 φ a := by
  change exists_simultaneous_valuation_witness 𝓑 φ (exists_embedding_tensor_retraction Y ⟨_, h⟩) = _
  rw [retraction_of_witness Y rfl]

theorem affine_eval_generator (l : Fin (𝓑.m + 1)) : affine_point_eval Y φ ⟨_, period_image_mem_generated_subalgebra Y l⟩ = φ (𝓑.ω l) := by
  have h : exists_simultaneous_valuation_witness 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [exists_simultaneous_valuation_witness, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : exists_simultaneous_valuation_witness 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [exists_simultaneous_valuation_witness, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← affine_eval_sum Y φ _ (h ▸ period_image_mem_generated_subalgebra Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem affine_point_eval_aeval (q : P.L[X]) : affine_point_eval Y φ ⟨_, aeval_mem_of_integral_coeffs Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← eval_single_eq_coordinate 𝓑 φ q, ← affine_eval_sum Y φ _ ((eval_single_eq_coordinate 𝓑 Y.y q).symm ▸ aeval_mem_of_integral_coeffs Y q)]
  congr 1
  exact Subtype.ext (eval_single_eq_coordinate 𝓑 Y.y q).symm

theorem map_affine_eval {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : generated_field_subalgebra Y) :
    ψ (affine_point_eval Y φ f) = affine_point_eval Y φ' f := by
  change ψ (exists_simultaneous_valuation_witness 𝓑 φ _) = exists_simultaneous_valuation_witness 𝓑 φ' _
  simp only [exists_simultaneous_valuation_witness, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def value_1 (p : 𝓑.sta_100 ⊕ ι) : generated_field_subalgebra Y →ₐ[P.L] P.L := affine_point_eval Y (P.x p)

def exists_eval_sub_eq_sum (p : 𝓑.sta_100 ⊕ ι) : generated_field_subalgebra Y →ₐ[P.L] PowerSeries P.L := affine_point_eval Y (RationalPolynomial.coefficient_series_hom 𝓑.D (P.x p))

theorem series_constant_coeff_eq_value (p : 𝓑.sta_100 ⊕ ι) (f : generated_field_subalgebra Y) :
    PowerSeries.constantCoeff (exists_eval_sub_eq_sum Y p f) = value_1 Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact map_affine_eval Y (RationalPolynomial.coefficient_series_hom 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [RationalPolynomial.taylor_map_apply, RationalPolynomial.derivation_taylor_series_1]) f

end FinitePolynomialIdentities
end Corollaries_1.Curves_1
