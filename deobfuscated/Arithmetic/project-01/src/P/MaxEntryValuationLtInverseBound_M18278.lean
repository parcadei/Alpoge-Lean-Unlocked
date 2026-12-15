import P.ReductionAndAtlasHypotheses_M18148
import P.AlgebraicRelationOfCofiniteSpecializat_M74661
import P.ScalarTowerPolynomialComparison_M38388
import P.ExistsNormalizedGenericPoint_M97477
import P.EvalWeightedHomogeneousScale_M02366
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.PolynomialValuation_6
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (is_polynomial_map N L)}

theorem power_series_evaluation_smul {k : Type} [Field k] (h : IntegralProjectiveFamily n d a b I) {φ : L →+* k} {x : Fin N → k} (o : power_series_evaluation_condition I φ x) {s : k} (z : s ≠ 0) : power_series_evaluation_condition I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [finite_prime_condition.scalar_of_preserves_annihilator φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem max_101 (vb : nonzero_val_witness_condition) {O : ValuationSubring L} {γ γ' : map_111 N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : ExponentialIntegrabilityBounds n a b e I γ) (matrix_mul_left_cancel_of_injective : ExponentialIntegrabilityBounds n a b e' I' γ') (dyadic_quadratic_valuation_bound : IntegralProjectiveFamily n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : SquareCornerBounds n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → power_series_evaluation_condition I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : ideal_pair_compatibility e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := prime_finset_condition_6.exists_dual_coordinate_matrix O' li
  obtain ⟨hS', h_loc_8641⟩ := prime_finset_condition_6.exists_det_one_independent_family O'.subtype hS
  have fr : IntegralDifferentialBasis I φ x fun i j => O'.subtype (w i j) := ⟨h_loc_8641, by rw [prime_finset_condition_6.frobenius_semilinear_generation h_loc_8641 hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨def_101, -, v1⟩ := r o fr
  refine valuation_aeval_le_pow hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' matrix_mul_left_cancel_of_injective (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) def_101.1 i h1
    fun s z => h2 k φ O' _ hO (power_series_evaluation_smul dyadic_quadratic_valuation_bound def_101 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open NumberFieldPolynomials_5 in
theorem prime_specialization_of_uniformizer (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (st : analytic_polynomial_condition_14) (mv : polynomial_analytic_condition_1) (com_124 : integral_projective_family_move_1) (vb : nonzero_val_witness_condition) (bounded_relation_complexity_of_section_coordinate : characteristic_radius_condition) : number_field_absolute_value_condition_38 := by
  intro N n d a b L _ O D I g exi_122 hD m' n' galois_valuation_estimate
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := galois_valuation_estimate.1
  obtain ⟨e', γ', matrix_mul_left_cancel_of_injective, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, matrix_sequence_hom⟩ := exists_primitive_residue_multiple O l g
  obtain ⟨t', M', hM', h_arg_10647⟩ := exists_primitive_residue_multiple O l g⁻¹
  have m : IntegralProjectiveFamily n d a b (move g I) := (com_124 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := bounded_relation_complexity_of_section_coordinate N n d a b e e' L L (RingHom.id L) _ I γ γ' (exists_polynomial_of_unit_derivative t g) can matrix_mul_left_cancel_of_injective (by rwa [recover_ideal_of_integral_family st m])
    (by rw [recover_ideal_of_integral_family st m, recover_ideal_of_integral_family st m', move_substitution_eq_move exists_subst_hom_preserving_constant mv m'])
  obtain ⟨c₁, r'⟩ := bounded_relation_complexity_of_section_coordinate N n d a b e' e L L (RingHom.id L) I _ γ' γ (exists_polynomial_of_unit_derivative t' g⁻¹) matrix_mul_left_cancel_of_injective can (by rwa [recover_ideal_of_integral_family st m']) (by
    rw [recover_ideal_of_integral_family st m, recover_ideal_of_integral_family st m', move_substitution_eq_move exists_subst_hom_preserving_constant mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := max_101 vb can matrix_mul_left_cancel_of_injective m' hγ galois_valuation_estimate lo' matrix_sequence_hom (hM ▸ r)
  have h1 := max_101 vb matrix_mul_left_cancel_of_injective can m hγ' n' lo h_arg_10647 (hM' ▸ r')
  have pr : (exists_polynomial_of_unit_derivative t' g⁻¹).val * (exists_polynomial_of_unit_derivative t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [exists_polynomial_of_unit_derivative, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := exi_109 st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨def_101, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨ist_100, f2, v2⟩ := r' _ _ def_101 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((exists_polynomial_of_unit_derivative t' g⁻¹).val.map φ).mulVec (((exists_polynomial_of_unit_derivative t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have le_mul_pow_succ_of_div_le := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 ist_100.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using le_mul_pow_succ_of_div_le)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero exi_122.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have spe_100 : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, spe_100, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end ProjectiveVarieties_1.PolynomialValuation_6

namespace ProjectiveVarieties_1

theorem ideal_valuation_of_reduction_atlas : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_38 := fun o => PolynomialValuation_6.prime_specialization_of_uniformizer o.subst o.sat o.move o.ideal_field_of_smooth_hypersurface o.matrix_linear_independence_4 o.ratio

end ProjectiveVarieties_1
