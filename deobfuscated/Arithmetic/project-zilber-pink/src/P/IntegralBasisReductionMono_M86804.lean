module
public import P.MapBasisReductionLe_M72451
public import P.DomainMul_M02695

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem basis_image_matrix_change (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * basis_image_matrix h.ω ι κ = basis_image_matrix h.ω ι κ' * (derivation_frame_base_change h.ω t).map (Int.castRingHom (prime_field_alg_closure P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : prime_field_alg_closure P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, basis_image_matrix, derivation_frame_base_change, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem map_integral_basis_reduction_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.integral_basis_reduction ι S).map (t.map ι) ≤ h.integral_basis_reduction ι (S.map (toF t)) := by
  unfold integral_basis_reduction
  rw [int_102.Sub.ring_map_comp_compatible, basis_image_matrix_change, ← int_102.Sub.ring_map_comp_compatible]
  refine int_102.Sub.map_monomial_1 _ (le_trans (h.A.relation_bound_map_int_matrix P (derivation_frame_base_change h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, derivation_frame_map_cast h.ω h.b h.b_eq]

theorem integral_basis_reduction_mono {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.integral_basis_reduction ι S ≤ h.integral_basis_reduction ι S' :=
  int_102.Sub.map_monomial_1 _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem integral_basis_reduction_top : h.integral_basis_reduction ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold integral_basis_reduction
  rw [map_top (h.e Unit), DenseRationalPlaceSystem.red_top]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (prime_field_alg_closure P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : prime_field_alg_closure P)
  have hs : basis_image_matrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [basis_image_matrix, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (basis_image_matrix h.ω ι Unit * s) := by
        rw [hs, int_102.Sub.map_one_1]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (basis_image_matrix h.ω ι Unit) := (int_102.Sub.ring_map_comp_compatible _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (basis_image_matrix h.ω ι Unit) := int_102.Sub.map_monomial_1 _ le_top

theorem integral_basis_reduction_inf_map (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.integral_basis_reduction ι (S ⊓ S'.exi_108 (toF t)) ≤ h.integral_basis_reduction ι S ⊓ (h.integral_basis_reduction ι S').exi_108 (t.map ι) := by
  refine le_inf (h.integral_basis_reduction_mono ι inf_le_left) ?_
  rw [← int_102.Sub.map_le_iff_le_comap_2]
  exact le_trans (h.map_integral_basis_reduction_le ι t _) (h.integral_basis_reduction_mono ι (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right))

end Ext

end com_125.Field
