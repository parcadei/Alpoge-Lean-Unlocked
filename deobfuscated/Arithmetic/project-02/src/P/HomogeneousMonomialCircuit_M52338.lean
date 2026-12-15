import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace adjoint_spectral_condition_of_local

open w_arith.V.SchemeSetting_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def det_linear_evaluations_eq_det_mul_det (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma fiber_weight_le_two : det_linear_evaluations_eq_det_mul_det L (1 : K) = 0 := by
  simp [det_linear_evaluations_eq_det_mul_det]

lemma coordinate_log_deriv_zero : det_linear_evaluations_eq_det_mul_det L (0 : K) = 0 := by
  simp [det_linear_evaluations_eq_det_mul_det]

lemma bounded_transcendence_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : det_linear_evaluations_eq_det_mul_det L (a * b) = det_linear_evaluations_eq_det_mul_det L a + det_linear_evaluations_eq_det_mul_det L b := by
  simp only [det_linear_evaluations_eq_det_mul_det, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma block_embedding_inv {a : K} (ha : a ≠ 0) : det_linear_evaluations_eq_det_mul_det L a⁻¹ = -det_linear_evaluations_eq_det_mul_det L a := by
  have h := bounded_transcendence_mul (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, fiber_weight_le_two] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma coordinate_log_deriv_pow {a : K} (ha : a ≠ 0) (n : ℕ) : det_linear_evaluations_eq_det_mul_det L (a ^ n) = (n : K) • det_linear_evaluations_eq_det_mul_det L a := by
  induction n with
  | zero => simp [fiber_weight_le_two]
  | succ n ih =>
    rw [pow_succ, bounded_transcendence_mul (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma coordinate_derivative_zpow {a : K} (ha : a ≠ 0) (j : ℤ) : det_linear_evaluations_eq_det_mul_det L (a ^ j) = (j : K) • det_linear_evaluations_eq_det_mul_det L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact coordinate_log_deriv_pow ha n
  · rw [zpow_negSucc, block_embedding_inv (pow_ne_zero _ ha), coordinate_log_deriv_pow ha, Int.cast_negSucc, neg_smul]

lemma coordinate_log_deriv_uniformizer_mul {O : ValuationSubring K} {π y : K} (h : uniformizer_condition O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ det_linear_evaluations_eq_det_mul_det L y = (j : K) • det_linear_evaluations_eq_det_mul_det L π + det_linear_evaluations_eq_det_mul_det L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have h_ne_zero_271 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have h_ne_zero_755 : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j h_ne_zero_271)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero h_ne_zero_755)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ h_ne_zero_755, mul_one]
    conv_lhs => rw [hyw]
    rw [bounded_transcendence_mul h_ne_zero_755 hw, coordinate_derivative_zpow hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => det_linear_evaluations_eq_det_mul_det L (v i)

lemma lam_succ (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma wedge_d_smul_eq_smul_lam (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • wedgeD_1 L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, wedgeD_1, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [det_linear_evaluations_eq_det_mul_det]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def HomogeneousMonomialCircuit (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma eq_zero_of_disjoint_supports : HomogeneousMonomialCircuit L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma homogeneous_circuit_transfer {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : HomogeneousMonomialCircuit L O O' π n x) (hy : HomogeneousMonomialCircuit L O O' π n y) :
    HomogeneousMonomialCircuit L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using shifted_commutator_sandwich_eq_zero a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using mul_106 a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma homogeneous_monomial_circuit_smul {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : HomogeneousMonomialCircuit L O O' π n x) :
    HomogeneousMonomialCircuit L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma homogeneous_monomial_circuit_sum {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, HomogeneousMonomialCircuit L O O' π n (x a)) : HomogeneousMonomialCircuit L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eq_zero_of_disjoint_supports
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact homogeneous_circuit_transfer (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma exterior_product_regular (h : uniformizer_condition O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    HomogeneousMonomialCircuit L O O' π m (ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [coordinate_log_deriv_zero] using (eq_zero_of_disjoint_supports : HomogeneousMonomialCircuit L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := coordinate_log_deriv_uniformizer_mul (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, lam_succ]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma exterior_product_coordinate_identity (h : uniformizer_condition O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    HomogeneousMonomialCircuit L O O' π (m + 1)
      (ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L y) * (ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [coordinate_log_deriv_zero] using (eq_zero_of_disjoint_supports : HomogeneousMonomialCircuit L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := coordinate_log_deriv_uniformizer_mul (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, lam_succ]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (det_linear_evaluations_eq_det_mul_det L w) (det_linear_evaluations_eq_det_mul_det L π)),
      neg_mul]

lemma exterior_circuit_mul_generator (h : uniformizer_condition O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : HomogeneousMonomialCircuit L O O' π n x) : HomogeneousMonomialCircuit L O O' π (n + 1) (ExteriorAlgebra.ι K (det_linear_evaluations_eq_det_mul_det L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine homogeneous_circuit_transfer (homogeneous_monomial_circuit_sum _ _ fun a _ => ?_) (homogeneous_monomial_circuit_sum _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact homogeneous_monomial_circuit_smul (h1 a).1 (exterior_product_coordinate_identity h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact homogeneous_monomial_circuit_smul (h2 a).1 (exterior_product_regular h y (n + 1) (u' a) (h2 a).2)

lemma logarithmic_wedge_bound (h : uniformizer_condition O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), HomogeneousMonomialCircuit L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [lam_succ]
    exact exterior_product_regular h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [lam_succ]
    exact exterior_circuit_mul_generator h (y 0) (logarithmic_wedge_bound h p _)

end adjoint_spectral_condition_of_local

theorem adjoint_spectral_condition_of_local : MatrixSplittingConditions := by
  intro L K _ _ _ p O O' π ω h exh_100
  obtain ⟨t, c, y, hc, rfl⟩ := exh_100
  have h_loc_20222 : adjoint_spectral_condition_of_local.HomogeneousMonomialCircuit L O O' π p
      ((gram_form_eq_quadratic_of_sum L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [gram_form_eq_quadratic_of_sum, Submodule.coe_sum, adjoint_spectral_condition_of_local.wedge_d_smul_eq_smul_lam]
    exact adjoint_spectral_condition_of_local.homogeneous_monomial_circuit_sum _ _ fun a _ =>
      adjoint_spectral_condition_of_local.homogeneous_monomial_circuit_smul (hc a) (adjoint_spectral_condition_of_local.logarithmic_wedge_bound h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := h_loc_20222
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [gram_form_eq_quadratic_of_sum, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], adjoint_spectral_condition_of_local.wedge_d_smul_eq_smul_lam, adjoint_spectral_condition_of_local.lam_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [adjoint_spectral_condition_of_local.wedge_d_smul_eq_smul_lam]

end w_arith.uniform_bombieri_lang
