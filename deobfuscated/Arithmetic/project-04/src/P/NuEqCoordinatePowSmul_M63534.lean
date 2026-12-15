import P.ComplexSpecializationOfMem_M91947
import P.SumDerivationsApplyEqSum_M93562

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def primitive_derivation_polynomial (D : PrimitiveElementDerivationData Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : polynomial_data_5 k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def primitive_derivation_functional (D : PrimitiveElementDerivationData Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (polynomial_data_5 k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : PrimitiveElementDerivationData Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem chart_equation_mem (i : Fin D.R) : primitive_derivation_polynomial D b i ∈ chart_submodule Y₀ Y g d b₀ b := by
  rw [D.pointwise_bound b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem chart_form_mem (a : Fin D.P) : primitive_derivation_functional D b a ∈ formsOn_1 Y₀ Y g d b₀ b := by
  rw [D.omega_comparison b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem nu_eq_coordinate_pow_smul (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • primitive_derivation_polynomial D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem omega_eq_coordinate_pow_smul (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • primitive_derivation_functional D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem chart_submodule_eq_span :
    chart_submodule Y₀ Y g d b₀ b = Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range (primitive_derivation_polynomial D b)) :=
  D.pointwise_bound b

theorem chart_forms_span :
    formsOn_1 Y₀ Y g d b₀ b = Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range (primitive_derivation_functional D b)) :=
  D.omega_comparison b

variable {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} {v : Module.Basis (Fin (n + 1)) K (polynomial_data_5 k K)}

theorem normalized_sigma_eq_sum (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (primitive_derivation_polynomial D b i) m * (polynomial_value_at (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : evaluation_linear_map (Y.x l) (primitive_derivation_polynomial D b i) =
      ∑ m, v.repr (primitive_derivation_polynomial D b i) m * polynomial_value_at (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (primitive_derivation_polynomial D b i)]
    simp only [map_sum, map_smul, polynomial_eval_eq_value_at, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.one_le_exponent]
  rw [D.coefficient_eq, ← polynomial_eval_eq_value_at, nu_eq_coordinate_pow_smul D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem normalized_theta_eq_sum (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (primitive_derivation_polynomial D b i) m * primitive_derivation_functional D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : primitive_derivation_functional D b a (primitive_derivation_polynomial D b i) =
      ∑ m, v.repr (primitive_derivation_polynomial D b i) m * primitive_derivation_functional D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (primitive_derivation_polynomial D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.one_le_exponent
    omega
  rw [D.indexed_row_identity, omega_eq_coordinate_pow_smul D b a, nu_eq_coordinate_pow_smul D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {auxiliary_matrix_minor : Fin n → Derivation k K K}

theorem normalized_u_eq_functional (wed_100 : ⇑v = derivation_polynomial_family_1 (indexed_monomial_value z a) auxiliary_matrix_minor (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = primitive_derivation_functional D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.valuation_one_sub_mul_eq_one, omega_eq_coordinate_pow_smul D b c, wed_100]
  simp only [derivation_polynomial_family_1, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem polynomial_value_div_eq_ratio (wed_100 : ⇑v = derivation_polynomial_family_1 (indexed_monomial_value z a) auxiliary_matrix_minor (Y.x b)) (l : Fin (Y.M + 1)) :
    polynomial_value_at (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [wed_100]
  simp [derivation_polynomial_family_1, polynomial_value_at]

theorem normalized_succ_eq_mul_minor (wed_100 : ⇑v = derivation_polynomial_family_1 (indexed_monomial_value z a) auxiliary_matrix_minor (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    polynomial_value_at (v m.succ) (Y.x l) / Y.x b = indexed_monomial_value z a m * auxiliary_matrix_minor m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [wed_100, Derivation.leibniz_div]
  simp only [derivation_polynomial_family_1, Fin.cons_succ, polynomial_value_at, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ chart_submodule Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ chart_submodule Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing_1 b q)

include hreg in
theorem repr_mem_local_ring (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (primitive_derivation_polynomial D b i) m ∈ Y.localRing_1 b q :=
  hreg _ (chart_equation_mem D b i) m

include ht in
theorem basis_functional_mem_local_ring (c : Fin D.P) (m : Fin (n + 1)) :
    primitive_derivation_functional D b c (v m) ∈ Y.localRing_1 b q := by
  obtain ⟨t, even_theta_relations_of_arithmetic_data, htv⟩ := ht m
  refine ⟨t, even_theta_relations_of_arithmetic_data, ?_⟩
  have := mem_dual_lattice_iff.mp (chart_form_mem D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem normalized_coordinate_mem_local_ring (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    polynomial_value_at (v m) (Y.x l) / Y.x b ∈ Y.localRing_1 b q := by
  obtain ⟨t, even_theta_relations_of_arithmetic_data, htv⟩ := ht m
  refine ⟨t, even_theta_relations_of_arithmetic_data, ?_⟩
  have := coordinate_ratio_mem_chart htv l
  rw [← polynomial_eval_eq_value_at, map_smul, smul_eq_mul, polynomial_eval_eq_value_at, mul_div_assoc] at this
  exact this

include ht in
theorem exists_scaled_dual_coordinates (m : Fin (n + 1)) : ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.exists_chart_for_parameter_fiber b, ∀ m', ∑ i, (r i : K) * v.repr (primitive_derivation_polynomial D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, even_theta_relations_of_arithmetic_data, htv⟩ := ht m
  rw [chart_submodule_eq_span D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.exists_chart_for_parameter_fiber b)).mp htv
  refine ⟨t, even_theta_relations_of_arithmetic_data, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem exists_scaled_dual_functionals : ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.exists_chart_for_parameter_fiber b,
    ∀ m', ∑ c, (r c : K) * primitive_derivation_functional D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => repr_mem_local_ring D b hreg i m
  choose s hsq hsP using hP
  let t : Y.exists_chart_for_parameter_fiber b := ∏ i, ∏ m, s i m
  have even_theta_relations_of_arithmetic_data : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (primitive_derivation_polynomial D b i) m ∈ Y.exists_chart_for_parameter_fiber b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, even_theta_relations_of_arithmetic_data, fun m => ?_⟩
  have complex_function_pairing : (t : K) • v.coord m ∈ formsOn_1 Y₀ Y g d b₀ b := by
    rw [mem_dual_lattice_iff]
    intro w hw
    rw [chart_submodule_eq_span D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.exists_chart_for_parameter_fiber b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [chart_forms_span D b] at complex_function_pairing
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.exists_chart_for_parameter_fiber b)).mp complex_function_pairing
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (polynomial_data_5 k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
