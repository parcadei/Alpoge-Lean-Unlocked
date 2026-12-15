import P.IntegralValuationPresentation_M93984
import P.PowDvdOfMemSupSpan_M84672

set_option autoImplicit false
namespace ProjectiveVarieties_1.B
open MvPolynomial
theorem analytic_derivative_bound_of_atlas : ArithmeticAtlasHypotheses → local_section_derivative_bound := by
  intro o N n d K R _ _ _ _ O π I x exists_monic_division_degree_bound ir m cont_diff_at_smul_fderiv_apply admissible_weight_valuation_bound_1
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I exists_monic_division_degree_bound m cont_diff_at_smul_fderiv_apply π ir
  obtain ⟨ev, exi_115⟩ : ∃ ev : is_polynomial_map N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : is_polynomial_map N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have residue_coordinate_1 : ∀ i, ev (X i) = x i := fun i => by rw [← exi_115, map_X, aeval_X]
  have assemble_modular_levels : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← exi_115, map_C, aeval_C]
    rfl
  have blo_104 : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => exi_115 f ▸ admissible_weight_valuation_bound_1.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := adjoint_translation_formula.pow_dvd_of_mem_sup_span ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((blo_104 f k h).2 z))) (assemble_modular_levels π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (blo_104 f k h).1 z) h
      have := (blo_104 _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* is_polynomial_map N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, assemble_modular_levels, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (adjoint_translation_formula.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [assemble_modular_levels, assemble_modular_levels]; exact map_div₀ _ _ _⟩) (by simp only [residue_coordinate_1]; exact admissible_weight_valuation_bound_1.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [exi_115]; exact le_mul_pow_succ_of_div_le⟩
  rw [exi_115, ← residue_coordinate_1, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end ProjectiveVarieties_1.B
