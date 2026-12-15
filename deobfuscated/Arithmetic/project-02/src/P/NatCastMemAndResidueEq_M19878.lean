module
public import P.ExistsEvenPeriodWitnesses_M57245

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem derivation_mem_of_mem_simple_adjoin {x : L} (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := exists_fraction_with_unit_denominator hx hc hW
  have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_residue hx).le
  have hd' : ∀ p : R.base_valuation_subring[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (residue_comp_eq hxW _).1 hd
  have h_le_7192 : (aeval x b)⁻¹ ∈ R.W := mem_iff_valuation_le_one.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem h_le_7192 2) (sub_mem (mul_mem (residue_comp_eq hxW b).1 (hd' a))
    (mul_mem (residue_comp_eq hxW a).1 (hd' b)))

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
private theorem nat_cast_mem_and_residue_eq (m : ℕ) : (m : L) ∈ R.W ∧ R.exists_surjective_residue_map_1 (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, residue_factorization_eq_coordinate_hom, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem IntegralDifferentialBasis.derivation_mem_of_parameter {x y : L} {n : ℕ} (h : R.IntegralDifferentialBasis x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have h_loc_6446 := h.dedekind_data_2.transcendental
  have h_loc_1835 : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, h_mem_530, hgy⟩ := h.exists_even_period_witnesses (pow_mem hy n)
  have h_loc_4379 : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have con_105 : ∀ j, d (g j : L) ∈ R.W := fun j => derivation_mem_of_mem_simple_adjoin h_loc_6446 d hd (g j).2 (h_mem_530 j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d h_loc_4379
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯
  let gb : Fin n → K := fun j => ⟨R.exists_surjective_residue_map_1 (g j), residue_of_mem_adjoin h_loc_6446 (g j).2⟩
  have hgb : ∀ j, algebraMap K ArithmeticCompatibility (gb j) = R.exists_surjective_residue_map_1 (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have h_measurable_43 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have h_le_8386 : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have h_loc_7833 : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (h_mem_530 j) (h_loc_1835 j)
  have h_loc_7876 : aeval (R.exists_surjective_residue_map_1 y) G = 0 := by
    have h0 : R.exists_surjective_residue_map_1 (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← h_loc_4379, sub_self, residue_mul_eq_zero]
    rw [residue_factorization_sub (h_loc_1835 n) (R.W.sum_mem fun j _ => h_loc_7833 j), residue_map_pow,
      residue_sum fun j _ => h_loc_7833 j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [reduction_mul_of_le_one (h_mem_530 j) (h_loc_1835 j), residue_map_pow]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K ArithmeticCompatibility := Module.Finite.of_basis b
  have hint : IsIntegral K (R.exists_surjective_residue_map_1 y) := .of_finite K _
  have htop : K⟮R.exists_surjective_residue_map_1 y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.exists_surjective_residue_map_1 (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.exists_surjective_residue_map_1 y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.exists_surjective_residue_map_1 (y ^ (j : ℕ)) ∈ K⟮R.exists_surjective_residue_map_1 y⟯
      rw [residue_map_pow]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have stable_subspace_of_commuting_span : (minpoly K (R.exists_surjective_residue_map_1 y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have h_loc_11510 : G = minpoly K (R.exists_surjective_residue_map_1 y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_measurable_43 (minpoly.dvd K _ h_loc_7876) (h_le_8386.trans stable_subspace_of_commuting_span.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [h_loc_11510]
    exact Algebra.IsSeparable.isSeparable K (R.exists_surjective_residue_map_1 y)
  have has_deriv_at_radial_eval : aeval (R.exists_surjective_residue_map_1 y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero h_loc_7876
  have h_loc_5629 : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (h_mem_530 j) (nat_cast_mem_and_residue_eq _).1) (h_loc_1835 _)
  have h_loc_5934 : R.exists_surjective_residue_map_1 u = aeval (R.exists_surjective_residue_map_1 y) (derivative G) := by
    rw [hu, residue_factorization_sub (mul_mem (nat_cast_mem_and_residue_eq n).1 (h_loc_1835 _)) (R.W.sum_mem fun j _ => h_loc_5629 j),
      reduction_mul_of_le_one (nat_cast_mem_and_residue_eq n).1 (h_loc_1835 _), (nat_cast_mem_and_residue_eq n).2, residue_map_pow,
      residue_sum fun j _ => h_loc_5629 j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [reduction_mul_of_le_one (mul_mem (h_mem_530 j) (nat_cast_mem_and_residue_eq _).1) (h_loc_1835 _),
      reduction_mul_of_le_one (h_mem_530 j) (nat_cast_mem_and_residue_eq _).1, (nat_cast_mem_and_residue_eq _).2, residue_map_pow]
  have hu1 : R.induced_real_valuation u = 1 := residue_ne_zero_iff_valuation_one.mp (h_loc_5934 ▸ has_deriv_at_radial_eval)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (h_loc_1835 _) (con_105 j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (residue_factorization_div hS hu1).1
  obtain ⟨c, h_loc_17032, rfl⟩ := h.exists_even_period_witnesses hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (h_loc_17032 j) (mul_mem (nat_cast_mem_and_residue_eq _).1 (mul_mem (h_loc_1835 _) hdy)))
    (mul_mem (h_loc_1835 _) (derivation_mem_of_mem_simple_adjoin h_loc_6446 d hd (c j).2 (h_loc_17032 j)))

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
