module
public import P.SumSmulDerivationApply_M30587
public import P.ResidueCongrMul_M72177

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily

private theorem aeval_mem_valuation_subring_of_coeffs_mem {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : witt_homogeneous_certificate r p γ K)
  {F : Type} [Field F] (z : w_arith.V.FieldValuedPoint K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (h_le_8091 : ∀ i, (X.W i)⁻¹ ∈ z.A) (com_102 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA h_le_8091 com_102

theorem val_coordinate_derivation (l : Fin (r + 1)) : z.val (X.coordinate_derivation l) = x l := com_102 (.inr l)

theorem integrality_of_power_relations (b l : Fin (r + 1)) : X.tangent_minor_cross_identity b l ∈ z.A := by
  rw [tangent_minor_cross_identity, div_eq_mul_inv]; exact mul_mem (hA _) (h_le_8091 _)

theorem specialize_coordinate_ratio_1 (b l : Fin (r + 1)) : z.val (X.tangent_minor_cross_identity b l) = based_coordinate x b l := by
  rw [tangent_minor_cross_identity, div_eq_mul_inv, coordinate_derivation, coordinate_derivation, residue_congr_mul z (hA (.inr l)) (h_le_8091 (.inr b)), com_102 (.inr l), based_coordinate, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.coordinate_derivation b = 0
  · have hxb : x b = 0 := by rw [← X.val_coordinate_derivation z hA h_le_8091 com_102, hb, place_val_zero]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, place_val_zero, hxb, inv_zero]
    rfl
  · rw [(map_inv_of_mem z (hA _) (h_le_8091 _) hb).1, com_102 (.inr b)]
    rfl

theorem symbol_coeff_mem_moment_submodule (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.thr_101 b ε l ∈ z.A := by
  unfold thr_101; split_ifs
  · exact add_mem (one_mem _) (X.integrality_of_power_relations z hA h_le_8091 com_102 b l)
  · exact X.integrality_of_power_relations z hA h_le_8091 com_102 b l

theorem theta_coordinate_derivation_specialization (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.thr_101 b ε l) = X.signed_based_coordinate x b ε l := by
  unfold thr_101 signed_based_coordinate; split_ifs
  · rw [has_value_at_add z (one_mem _) (X.integrality_of_power_relations z hA h_le_8091 com_102 b l), val_100, X.specialize_coordinate_ratio_1 z hA h_le_8091 com_102]
  · exact X.specialize_coordinate_ratio_1 z hA h_le_8091 com_102 b l

theorem exists_radius_estimate (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.weighted_norm_mul_le b ε l ∈ z.A := by
  unfold weighted_norm_mul_le; split_ifs
  · exact one_mem _
  · exact X.symbol_coeff_mem_moment_submodule z hA h_le_8091 com_102 b ε l

theorem eval_weighted_coordinate (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.weighted_norm_mul_le b ε l) = X.valuation_unit_chart_of_integral x b ε l := by
  unfold weighted_norm_mul_le valuation_unit_chart_of_integral; split_ifs
  · exact val_100 z
  · exact X.theta_coordinate_derivation_specialization z hA h_le_8091 com_102 b ε l

theorem etale_eval_mem_minimal_prime (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine aeval_mem_valuation_subring_of_coeffs_mem z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.integrality_of_power_relations z hA h_le_8091 com_102 b j

theorem eval_coeff_eq_projective (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.projective_coefficient c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.tangent_minor_cross_identity b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.integrality_of_power_relations z hA h_le_8091 com_102 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.tangent_minor_cross_identity b) a)) = Sum.elim c (based_coordinate x b) := by
    funext a
    rcases a with j | j
    · exact com_102 (.inl j)
    · exact X.specialize_coordinate_ratio_1 z hA h_le_8091 com_102 b j
  rw [coeff, (place_aeval z _ hm _).2, projective_coefficient, he]

theorem valuation_comparison_eq_local_coordinate (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.valuation_comparison_of_linear_forms b ε φ a) = X.local_coordinate_choice c x b ε φ a := by
  rcases a with j | t
  · exact com_102 (.inl j)
  · exact X.theta_coordinate_derivation_specialization z hA h_le_8091 com_102 b ε (φ t)

theorem jacobian_of_adapted_derivations (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100)
    (blo_104 : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.projective_coefficient c x b (X.J s t) (φ t) * X.valuation_unit_chart_of_integral x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms b ε φ)) := by
  have h_mem_1352 : X.coordinate_derivation b ≠ 0 := fun h => hb (by rw [← X.val_coordinate_derivation z hA h_le_8091 com_102, h, place_val_zero])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.weighted_norm_mul_le b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.etale_eval_mem_minimal_prime z hA h_le_8091 com_102 _ _ _) (X.exists_radius_estimate z hA h_le_8091 com_102 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.coordinate_expansion_sum hX has_deriv_at_radial_eval b h_mem_1352 ε s, place_val_linear_combination z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (blo_104 (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [residue_congr_mul z (mul_mem (hP φ) hU) (blo_104 (b, ε, φ)), residue_congr_mul z (hP φ) hU,
    has_value_at_prod z _ _ fun t => mul_mem (X.etale_eval_mem_minimal_prime z hA h_le_8091 com_102 _ _ _) (X.exists_radius_estimate z hA h_le_8091 com_102 _ _ _),
    has_value_at_prod z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [residue_congr_mul z (X.etale_eval_mem_minimal_prime z hA h_le_8091 com_102 _ _ _) (X.exists_radius_estimate z hA h_le_8091 com_102 _ _ _),
      X.eval_coeff_eq_projective z hA h_le_8091 com_102, X.eval_weighted_coordinate z hA h_le_8091 com_102]
  · exact Finset.prod_congr rfl fun j _ => com_102 _

end Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
