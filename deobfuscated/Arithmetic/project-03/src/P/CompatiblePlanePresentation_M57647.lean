module
public import P.SizeResultantLeIterate_M86919
public import P.SectionEvaluationFamily_M31654
import all P.SectionEvaluationFamily_M31654

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem relation_of_field_presentation {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : coeff_eq_one_and_nat_degree_le n E)
    (hxy : PlaneFunctionFieldPresentation x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.finite_dimensional_of_algebraic_subextension
  have hnorm := hxy.resultant_eq_algebra_norm (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).nat_degree_eq, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem WeightedRingFiltration.compatible_plane_presentation {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : coeff_eq_one_and_nat_degree_le n E) {π : R[X]} (hπ : coeff_eq_one_and_nat_degree_le m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (hle_121 : ν.energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b)
    (hQ : ν.energy_gap_le_perturbed_norm_sq.size Q ≤ G^[i] b) (hπ' : ν.map_pow_and_aeval_of_map_mul_right.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (h_le_7006 : ν.size ρ ≤ G^[i] b) (h_ne_zero_1154 : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.energy_gap_le_perturbed_norm_sq.size U ≤ G^[i + 50] b ∧ ν.map_pow_and_aeval_of_map_mul_right.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        PlaneFunctionFieldPresentation x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have h_loc_7783 : Q.natDegree ≤ G^[i] b := ν.map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hQ
  obtain ⟨u, v, -, -, huv, -, wed_100⟩ :=
    ν.map_pow_and_aeval_of_map_mul_right.exists_polynomials_of_degree_lt hG hle_121 hQ hn' h_loc_7783 hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.map_pow_and_aeval_of_map_mul_right.size r ≤ G^[i + 5] b := ν.map_pow_and_aeval_of_map_mul_right.size_resultant_le_iterate hG hle_121 hQ hn' h_loc_7783
  set h_loc_24273 : R[X][X] := π.map C - C (C ρ * X + C c)
  have h_le_7701 : h_loc_24273.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have coefficient_linear_map_3 : ν.map_pow_and_aeval_of_map_mul_right.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.map_pow_and_aeval_of_map_mul_right.lev_100 hG (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG h_le_7006) (by omega)) (ν.cubic_coordinate_le hG))
      (hG.up (ν.size_const_le_iterate hG hc) (by omega))
  have h_le_5690 : ν.energy_gap_le_perturbed_norm_sq.size h_loc_24273 ≤ G^[i + 5] b :=
    hG.up (ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.size_map_constant_le hG hπ') (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG coefficient_linear_map_3)) (by omega)
  have h_loc_1135 : ν.energy_gap_le_perturbed_norm_sq.size (r.map C) ≤ G^[i + 5] b := ν.size_map_constant_le hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.minpoly_nat_degree_le_of_size hG hr
  have h_loc_9908 : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.map_pow_and_aeval_of_map_mul_right.exists_polynomials_of_degree_lt hG h_le_5690 h_loc_1135 h_loc_9908 hrd h_le_7701 natDegree_map_le (Or.inl hm.ne')
  have hD : ν.map_pow_and_aeval_of_map_mul_right.size (resultant h_loc_24273 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.map_pow_and_aeval_of_map_mul_right.size_resultant_le_iterate hG h_le_5690 h_loc_1135 h_loc_9908 hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.map_pow_and_aeval_of_map_mul_right.size w ≤ G^[i + 2] b :=
    ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG h_ne_zero_1154) (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG hπ' (ν.size_const_le_iterate hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have h_loc_554 : ν.map_pow_and_aeval_of_map_mul_right.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have exists_weighted_homogeneous_monic_relation : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hb') (by omega))
    have h_loc_16179 : ∀ j, ν.map_pow_and_aeval_of_map_mul_right.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.integral_structure_iteration_bound hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.map_pow_and_aeval_of_map_mul_right.valuation_evaluation_bounded_by_coefficients hG (ν.map_pow_and_aeval_of_map_mul_right.size_le_of_degree_coeff_le hG exists_weighted_homogeneous_monic_relation h_loc_16179) (ν.cubic_coordinate_le hG)
  have h_loc_5758 : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_ne_zero_999 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have h_ne_zero_614 : ψ h_loc_24273 = 0 := by
    have h_loc_17569 : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_loc_24273, map_sub, h_loc_5758, h_ne_zero_999, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * h_loc_17569
  have hcomp : (resultant h_loc_24273 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, h_ne_zero_614, zero_mul, zero_add, h_loc_5758, h_ne_zero_999] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant h_loc_24273 (r.map C) m r.natDegree,
    hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (i := i + 24) (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG h_loc_554) (hG.up wed_100 (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy h_ne_zero_368
    have hr0 : r.map φ ≠ 0 := relation_of_field_presentation φ hE hxy Q h_ne_zero_368
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_loc_24273 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_loc_24273, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact compatible_sections_subring.resultant_affine_shift_ne_zero hm (hπ.map _) hr0 natDegree_map_le hc0

theorem compatible_sections_subring.exists_bounded_section_polynomial {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (compatible_sections_subring F H)[X]) (hD : ∀ o, D.map (compatible_sections_subring.value_1 o) ≠ 0) :
    ∃ l : (compatible_sections_subring F H)[X], polynomial_degree_relation D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_1 o)).natDegree
  obtain ⟨l, hl', hl⟩ := exists_bounded_nonzero_polynomial
    (fun o => X ^ s o * (C (D.map (value_1 o)).leadingCoeff⁻¹ * (1 : (compatible_sections_subring F H)[X]).map (value_1 o)))
    (D.natDegree + (1 : (compatible_sections_subring F H)[X]).natDegree)
    (fun o => (nat_degree_shift_map_le 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (normalized_coeff_mem_sections 1 D s)
  refine ⟨l, section_evaluation_family.polynomial_condition_descends fun o => ?_, by simpa using hl'⟩
  unfold polynomial_degree_relation
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (degree_condition_normalized (hD o) natDegree_map_le).1

end w_arith.scalar_extension_condition_1
