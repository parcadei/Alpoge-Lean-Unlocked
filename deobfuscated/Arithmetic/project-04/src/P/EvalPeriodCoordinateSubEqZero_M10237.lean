import Mathlib
import P.CompareCompatibleMatrixImages_M05895

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2 residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

noncomputable section

theorem exists_solution_of_independent_rows {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {m : ℕ}

theorem weierstrass_coordinate_derivative (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (projective_residue_value Λ u w (definable_exists_coordinates i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (w i) := by
  rw [weierstrass_directional_evaluation, map_sub, coordinate_weight_eq, show (MvPolynomial.C c : GeneratedDegreeBound) = algebraMap ℂ GeneratedDegreeBound c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, integer_constraint_entry, MvPolynomial.aeval_X, period_component_apply]
  simp only [PeriodPairCorrespondence.weierstrass_function_component, smul_eq_mul, map_ofNat]
  ring

theorem eval_period_coordinate_sub_eq_zero (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (projective_residue_value Λ u w (definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i (w i)))) = 0 := by
  rw [aeval_residue_value, map_sub, definable_exists_coordinates, MvPolynomial.aeval_X, period_coordinate_cast_add, MvPolynomial.aeval_C]
  simp

theorem exists_linear_approximation_mod_square (hinj : small_range_polynomial_system_hypothesis) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinate_subspace J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    ∀ r ∈ power_series_ideal_1 m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • projective_residue_value Λ u w (definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i (w i))) ∈ power_series_ideal_1 m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := exists_solution_of_independent_rows u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (w i), mem_ideal_square_of_low_coeffs_zero _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • projective_residue_value Λ u w (definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, eval_period_coordinate_sub_eq_zero, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, weierstrass_coordinate_derivative]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := weierstrass_derivative_ne_zero hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem power_series_jet_interpolation (hinj : small_range_polynomial_system_hypothesis) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinate_subspace J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ characteristic_locus J (2 * n), f - projective_residue_value Λ u w q ∈ power_series_ideal_1 m ^ n :=
  multiplicative_filtration_bound (projective_residue_value Λ u w) (projective_residue_value_smul Λ u w) (characteristic_locus J) (one_mem_characteristic_locus J) (characteristic_locus_mono J) (mul_mem_characteristic_locus J) J
    (fun i => definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i (w i)))
    (fun i hi => Submodule.sub_mem _ (coordinate_mem_characteristic_locus J i hi) (constant_mem_character_space J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (eval_period_coordinate_sub_eq_zero Λ u w i))
    (exists_linear_approximation_mod_square Λ hinj J u hu hli w hw)

theorem coordinate_subspace_separation (hinj : small_range_polynomial_system_hypothesis) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ coordinate_subspace J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (h_loc_7564 : ∀ γ ∈ Γ, γ ∈ coordinate_subspace J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinate_period_subgroup Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ characteristic_locus J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - projective_residue_value Λ u (p1 + γ) q ∈ power_series_ideal_1 m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ characteristic_locus J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      projective_residue_value Λ u (p1 + γ') g ∈ power_series_ideal_1 m ∧ constantCoeff (projective_residue_value Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := weierstrass_translate_separation Λ hinj J p1 γ γ' (h_loc_7564 γ hc.1) (h_loc_7564 γ' hc.2.1)
        (fun i hi => not_mem_lattice_of_two_mul_not_mem _ _ (h2 γ hc.1 i hi))
        (fun i hi => not_mem_lattice_of_two_mul_not_mem _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ characteristic_locus J 3, MvPolynomial.aeval (Λ.exists_bounded_degree_map (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.exists_bounded_degree_map (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨definable_exists_coordinates i, characteristic_locus_mono J (by norm_num) (coordinate_mem_characteristic_locus J i hi), ?_⟩
          rw [definable_exists_coordinates, MvPolynomial.aeval_X, MvPolynomial.aeval_X, period_coordinate_cast_add, period_coordinate_cast_add]
          exact h
        · refine ⟨integer_constraint_entry i, integer_constraint_mem_characteristic_locus J i hi, ?_⟩
          rw [integer_constraint_entry, MvPolynomial.aeval_X, MvPolynomial.aeval_X, period_component_apply, period_component_apply]
          exact h
      obtain ⟨V, hV, eva_108⟩ := key
      set a := MvPolynomial.aeval (Λ.exists_bounded_degree_map (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.exists_bounded_degree_map (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := mul_mem_characteristic_locus J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (constant_mem_character_space J 0 _)
          (Submodule.sub_mem _ hV (constant_mem_character_space J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, aeval_residue_value, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [aeval_residue_value, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr eva_108)
    · exact ⟨1, characteristic_locus_mono J (Nat.zero_le 3) (one_mem_characteristic_locus J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G h_measurable_43 hG using hsep
  set e : (Fin 4 → ℂ) → GeneratedDegreeBound := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have h_mem_1277 : ∀ γ, e γ ∈ characteristic_locus J (3 * n * Γ.card) := by
    intro γ
    have := prod_mem_characteristic_locus J (3 * n) (Γ.erase γ) _ (fun γ' _ => pow_mem_characteristic_locus J 3 _ (h_measurable_43 γ γ') n)
    exact characteristic_locus_mono J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have h_mem_919 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → projective_residue_value Λ u (p1 + γ') (e γ) ∈ power_series_ideal_1 m ^ n := by
    intro γ hγ γ' hγ' eva_108
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨eva_108.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' eva_108).1 n
  have h_mem_2397 : ∀ γ ∈ Γ, IsUnit (projective_residue_value Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ characteristic_locus J (2 * n), γ ∈ Γ →
      t γ - projective_residue_value Λ u (p1 + γ) q * projective_residue_value Λ u (p1 + γ) (e γ) ∈ power_series_ideal_1 m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := h_mem_2397 γ hγ
      obtain ⟨q, hq, hqm⟩ := power_series_jet_interpolation Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - projective_residue_value Λ u (p1 + γ) q * projective_residue_value Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - projective_residue_value Λ u (p1 + γ) q) * projective_residue_value Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q h_monic_31 hQ using hloc
  refine ⟨∑ h_ne_zero_397 ∈ Γ, Q h_ne_zero_397 * e h_ne_zero_397, Submodule.sum_mem _ fun h_ne_zero_397 _ =>
    mul_mem_characteristic_locus J _ _ _ _ (h_monic_31 h_ne_zero_397) (h_mem_1277 h_ne_zero_397), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun h_ne_zero_397 h_ne_zero_669 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (h_mem_919 h_ne_zero_397 (Finset.mem_of_mem_erase h_ne_zero_669) γ hγ
    (Finset.ne_of_mem_erase h_ne_zero_669))

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal
