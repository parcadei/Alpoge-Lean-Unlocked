import Mathlib
import P.EvaluationFieldCondition_M90011
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G

namespace MatrixLinearIndependence

theorem lattice_multiplier_ne_zero (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : 0 < g.det)
    (h1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂)
    (h2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂) : β ≠ 0 := by
  intro hb
  subst hb
  have e1 := LinearIndependent.pair_iff.mp L.indep (g 0 0 : ℝ) (g 0 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h1)
  have e2 := LinearIndependent.pair_iff.mp L.indep (g 1 0 : ℝ) (g 1 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h2)
  have a : g 0 0 = 0 := by exact_mod_cast e1.1
  have b : g 0 1 = 0 := by exact_mod_cast e1.2
  have c : g 1 0 = 0 := by exact_mod_cast e2.1
  have d : g 1 1 = 0 := by exact_mod_cast e2.2
  rw [Matrix.det_fin_two, a, b, c, d] at dif_105
  simp at dif_105

end MatrixLinearIndependence

theorem weierstrass_coordinate_matrix_condition : EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.intermediate_field_matrix_condition_11 := by
  intro L β g hprim dif_105 h1 h2
  have hb := MatrixLinearIndependence.lattice_multiplier_ne_zero L β g dif_105 h1 h2
  obtain ⟨γ, γ', hg⟩ := EllipticFunctionArithmetic.J.finite_matrix_result g hprim dif_105
  have hγ := γ.2
  have hγ' := γ'.2
  rw [Matrix.det_fin_two] at hγ hγ'
  have entry : ∀ i j, g i j = ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * EllipticFunctionArithmetic.J.coefficient_bound_of_algebraic_independence g.det *
      (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by rw [← hg]
  have h_loc_3127 := entry 0 0
  have ad_mul_vec_mem := entry 0 1
  have le_add_left_1 := entry 1 0
  have bracket_mem_second_step := entry 1 1
  simp only [EllipticFunctionArithmetic.J.coefficient_bound_of_algebraic_independence, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h_loc_3127 ad_mul_vec_mem le_add_left_1 bracket_mem_second_step
  set p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set p' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have decode_assignment : -r' * g 0 0 + p' * g 1 0 = r := by
    rw [h_loc_3127, le_add_left_1]; linear_combination r * hγ'
  have E2 : -r' * g 0 1 + p' * g 1 1 = s := by
    rw [ad_mul_vec_mem, bracket_mem_second_step]; linear_combination s * hγ'
  have h_loc_12999 : (-(r' : ℂ)) * (g 0 0 : ℂ) + (p' : ℂ) * (g 1 0 : ℂ) = (r : ℂ) := by exact_mod_cast decode_assignment
  have h_loc_14698 : (-(r' : ℂ)) * (g 0 1 : ℂ) + (p' : ℂ) * (g 1 1 : ℂ) = (s : ℂ) := by exact_mod_cast E2
  have h_loc_1431 : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hγ
  have h_mem_1573 : ∀ y ∈ L.lattice, β * y ∈ L.lattice := by
    intro y hy
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨m * g 0 0 + n * g 1 0, m * g 0 1 + n * g 1 1, ?_⟩
    push_cast
    linear_combination (-(m : ℂ)) * h1 - (n : ℂ) * h2
  refine ⟨((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β, fun z => ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨a * s - b * r, PeriodPair.mem_lattice.mpr ⟨(b * p - a * q) * (-r'), (b * p - a * q) * p', ?_⟩⟩
    apply mul_left_cancel₀ hb
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    rw [mul_sub, mul_left_comm, hw]
    push_cast
    linear_combination hab + ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) * h_loc_1431
      - ((b : ℂ) * p - (a : ℂ) * q) * (r' : ℂ) * h1 + ((b : ℂ) * p - (a : ℂ) * q) * (p' : ℂ) * h2
      + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₁ * h_loc_12999 + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₂ * h_loc_14698
  · have hm := h_mem_1573 _ hk
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    have h_le_3285 : β * ((k : ℂ) * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β)) ∈ L.lattice := by
      rw [mul_left_comm, hw]
      exact PeriodPair.mem_lattice.mpr ⟨k * p, k * q, by push_cast; ring⟩
    have := add_mem hm h_le_3285
    rwa [← mul_add, sub_add_cancel] at this

end EllipticFunctionArithmetic.G
