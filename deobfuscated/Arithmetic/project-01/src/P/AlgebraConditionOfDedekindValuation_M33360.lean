import P.BihomogeneousAtlasHypotheses_M32477
import P.PowDvdOfMemSupSpan_M84672
import P.PowDvdOfMemSupSpan_M32968

set_option autoImplicit false
namespace ProjectiveVarieties_1.D
open MvPolynomial
theorem algebra_condition_of_dedekind_valuation : DedekindValuationHypotheses → homogeneous_representatives_mod_ideal → function_field_valuation_existence := by
  intro o matrix_reduction_of_auxiliary_bounds N n d a b K _ _ O I m cont_diff_at_smul_fderiv_apply R _ _ x admissible_weight_valuation_bound_1
  obtain ⟨-, p0, measure_element, e, cn⟩ := matrix_reduction_of_auxiliary_bounds N n d a b K O I m cont_diff_at_smul_fderiv_apply
  obtain ⟨ev, exi_115⟩ : ∃ ev : is_polynomial_map N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : is_polynomial_map N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have residue_coordinate_1 : ∀ i, ev (X i) = x i := fun i => by rw [← exi_115, map_X, aeval_X]
  have assemble_modular_levels : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← exi_115, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : is_polynomial_map N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ exi_118 (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((admissible_weight_valuation_bound_1.1 _ k (h.map _)).2 ((exi_115 f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (measure_element l))
  obtain ⟨V, v1, v2, v3⟩ := adjoint_mem_and_neg_eigenvalue.pow_dvd_of_mem_sup_span ev assemble_modular_levels p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.adjoint_translation_formula.scalar_tower_of_partial_relations ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, evr_100, blm_100, def_100⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← exi_115]
        exact (admissible_weight_valuation_bound_1.1 _ _ q).1 t)
      have := (admissible_weight_valuation_bound_1.1 _ _ (q.sub ((evr_100.map _).C_mul c))).1 def_100
      rw [map_sub, exi_115, map_mul ev, map_pow, map_mul, aeval_C, exi_115, sub_eq_zero] at this
      exact ⟨c, f₀, evr_100, blm_100, this⟩) (B.adjoint_translation_formula.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [assemble_modular_levels, assemble_modular_levels]; exact map_div₀ _ _ _⟩) (by simp only [residue_coordinate_1]; exact admissible_weight_valuation_bound_1.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [exi_115]; exact v3⟩
  rw [exi_115, ← residue_coordinate_1, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => measure_element i (p0.mem_of_pow_mem k c)
end ProjectiveVarieties_1.D
