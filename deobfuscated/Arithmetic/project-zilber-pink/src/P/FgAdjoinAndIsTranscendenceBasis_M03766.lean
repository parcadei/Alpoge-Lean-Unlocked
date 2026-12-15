import P.EtaleSolutionProductRatio_M03217

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g : ℕ}

namespace PadicComplexValuation
variable {ν : Type} {φ : ν → invariant_forms_submodule g → ℂ} {b b' : ℕ} {f f' : invariant_forms_submodule g → ℂ}
theorem const (z : ℂ) : PadicComplexValuation φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem exists_complex_lattice_realization (a : ν) : PadicComplexValuation φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : PadicComplexValuation φ b f) (hb : b ≤ b' := by norm_num) : PadicComplexValuation φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : PadicComplexValuation φ b f) (e : ∀ v ∈ ReductionCompatible g, f' v = f v) : PadicComplexValuation φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v wed_100 => (e v wed_100).trans (h2 v wed_100)⟩
theorem add (h : PadicComplexValuation φ b f) (h' : PadicComplexValuation φ b f') : PadicComplexValuation φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v wed_100 => by rw [map_add, ← h2 v wed_100, ← h4 v wed_100]⟩
theorem mul (h : PadicComplexValuation φ b f) (h' : PadicComplexValuation φ b' f') : PadicComplexValuation φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v wed_100 => by rw [map_mul, ← h2 v wed_100, ← h4 v wed_100]⟩
theorem coeff_mul_sub_extremes_mem (z : ℂ) (h : PadicComplexValuation φ b f) : PadicComplexValuation φ b fun v => z * f v := ((const z : PadicComplexValuation φ 0 _).mul h).mono (by omega)
theorem exi_106 (h : PadicComplexValuation φ b f) : PadicComplexValuation φ b fun v => -f v := (h.coeff_mul_sub_extremes_mem (-1)).congr fun _ _ => by ring
theorem fg_adjoin_and_is_transcendence_basis (h : PadicComplexValuation φ b f) (h' : PadicComplexValuation φ b f') : PadicComplexValuation φ b fun v => f v - f' v := (h.add h'.exi_106).congr fun _ _ => by ring
theorem pol_100 {ι : Type} (s : Finset ι) {F : ι → invariant_forms_submodule g → ℂ} (h : ∀ i, PadicComplexValuation φ b (F i)) : PadicComplexValuation φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem witt_filtration_finset_prod {ι : Type} (s : Finset ι) {F : ι → invariant_forms_submodule g → ℂ} (h : ∀ i, PadicComplexValuation φ b (F i)) :
    PadicComplexValuation φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : invariant_forms_submodule g → Matrix n n ℂ} (h : ∀ i j, PadicComplexValuation φ b fun v => A v i j) :
    PadicComplexValuation φ (Fintype.card n * b) fun v => (A v).det :=
  (pol_100 Finset.univ fun σ : Equiv.Perm n => (witt_filtration_finset_prod Finset.univ fun i => h (σ i) i).coeff_mul_sub_extremes_mem ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → invariant_forms_submodule g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : PadicComplexValuation φ b f) : PadicComplexValuation φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v wed_100 => by
    rw [h2 v wed_100, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end PadicComplexValuation

namespace P
def root_coroot_compatibility_3 (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (g : ℕ) : Subalgebra ℂ (ConjugatePeriodLattice g → ℂ) where
  carrier := {F | bounded_correction_condition F}
  mul_mem' a b := ((exists_eq_of_mixed_moments g).2.2.1 _ _ a b).2
  add_mem' a b := ((exists_eq_of_mixed_moments g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (exists_eq_of_mixed_moments g).1 z
section
variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition)
include exists_eq_of_mixed_moments
theorem exp_condition_const (z : ℂ) : bounded_correction_condition fun _ : ConjugatePeriodLattice g => z := (exists_eq_of_mixed_moments g).1 z
theorem one_satisfies_period_condition : bounded_correction_condition (1 : ConjugatePeriodLattice g → ℂ) := (exists_eq_of_mixed_moments g).1 1
theorem bounded_correction_dot (w : ConjugatePeriodLattice g) : bounded_correction_condition fun u => u ⬝ᵥ w := ((exists_eq_of_mixed_moments g).2.1 w).1
theorem bounded_correction_specialize (w : ConjugatePeriodLattice g) : bounded_correction_condition (specialize_integer_variables w) := ((exists_eq_of_mixed_moments g).2.1 w).2
theorem bounded_correction_coordinate (i : Fin g) : bounded_correction_condition fun u : ConjugatePeriodLattice g => u i := by simpa using bounded_correction_dot exists_eq_of_mixed_moments (Pi.single i 1)
theorem hasse_deriv_mul {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : bounded_correction_condition fun u => F u * F' u := (root_coroot_compatibility_3 exists_eq_of_mixed_moments g).mul_mem h h'
theorem period_condition_add {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : bounded_correction_condition fun u => F u + F' u := (root_coroot_compatibility_3 exists_eq_of_mixed_moments g).add_mem h h'
theorem bounded_correction_sub {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : bounded_correction_condition fun u => F u - F' u := (root_coroot_compatibility_3 exists_eq_of_mixed_moments g).sub_mem h h'
theorem bounded_correction_pow {F : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (k : ℕ) : bounded_correction_condition fun u => F u ^ k := (root_coroot_compatibility_3 exists_eq_of_mixed_moments g).pow_mem h k
theorem bounded_correction_sum {ι : Type} (s : Finset ι) {F : ι → ConjugatePeriodLattice g → ℂ} (h : ∀ i, bounded_correction_condition (F i)) : bounded_correction_condition fun u => ∑ i ∈ s, F i u := by
  have : bounded_correction_condition (∑ i ∈ s, F i) := (root_coroot_compatibility_3 exists_eq_of_mixed_moments g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem period_bounded_correction (M : ℕ) (v : invariant_forms_submodule g) (i : Fin g) : bounded_correction_condition (invariant_form_period M v i) := bounded_correction_dot exists_eq_of_mixed_moments fun j => (transpose_pair_matrix_mul_self M v)⁻¹ j i
theorem mem_weight_submonoid_of_reduction {v : invariant_forms_submodule g} (h : v ∈ ReductionCompatible g) : v ∈ weight_submonoid g := (exists_eq_of_mixed_moments g).2.2.2.1 h
theorem analytic_relation_transform (M : ℕ) (c : FiniteRelationWitnesses g M) : AnalyticLinearTransform (relation_witness_compatible M c) := ((exists_eq_of_mixed_moments g).2.2.2.2.2.2.2 M c 0).1
theorem automorphic_norm_analytic {M : ℕ} (hM : RationalMatrixFamilyBounds g M) (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) : AnalyticLinearTransform (EvenAutomorphicFunctionConditions M k c) :=
  (exists_eq_of_mixed_moments g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (hμ : AnalyticLinearTransform μ) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g)
include hμ
omit exists_eq_of_mixed_moments in
theorem AnalyticLinearTransform.coeff_mul_sub_extremes_mem (z : ℂ) (F : ConjugatePeriodLattice g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include wed_100
omit exists_eq_of_mixed_moments in
theorem AnalyticLinearTransform.add' {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v wed_100
theorem AnalyticLinearTransform.sub' {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' wed_100 (bounded_correction_sub exists_eq_of_mixed_moments h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem AnalyticLinearTransform.pol_100 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → ConjugatePeriodLattice g → ℂ} (h : ∀ i, bounded_correction_condition (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.coeff_mul_sub_extremes_mem (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' wed_100 (hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (h a)) (bounded_correction_sum exists_eq_of_mixed_moments s fun i => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (h i)), ih, hμ.coeff_mul_sub_extremes_mem]
end

theorem transfer_derivation_symmetric (M : ℕ) (v : invariant_forms_submodule g) (i j : Fin g) : transfer_derivation_bounds M v j i = transfer_derivation_bounds M v i j := by
  have h : (local_number_field_estimate M v)ᵀ = local_number_field_estimate M v := by ext i j; simp [local_number_field_estimate, mul_comm]
  have : (transfer_derivation_bounds M v)ᵀ = transfer_derivation_bounds M v := by simp [transfer_derivation_bounds, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def ScaledLaurentMonomialData (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem prod_vars_is_homogeneous {G G' : ℕ → ℂ → ℂ} (h : ScaledLaurentMonomialData G 3) (h' : ScaledLaurentMonomialData G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem deriv_eq_sum_of_weighted_sum {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem addition_formula_derivatives {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : ScaledLaurentMonomialData a 4)
    (hb : ScaledLaurentMonomialData b 4) (hG : ∀ d, ScaledLaurentMonomialData (G d) 3) (hG' : ∀ d, ScaledLaurentMonomialData (G' d) 3) (exi_122 : b 0 0 = 1) (blm_100 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have two_mul_I_ne_zero := fun s => deriv_eq_sum_of_weighted_sum (deriv_eq_sum_of_weighted_sum (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => prod_vars_is_homogeneous (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((prod_vars_is_homogeneous (hG d) (hG' d) 1 0 s (-1) t).fun_add ((prod_vars_is_homogeneous (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have complex_block_matrix : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [exi_122] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have mutual_dependence_and_separation_1 := deriv_eq_sum_of_weighted_sum (deriv_eq_sum_of_weighted_sum complex_block_matrix (A 0 (by norm_num)) fun d t => prod_vars_is_homogeneous (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((prod_vars_is_homogeneous (hG d) (hG' d) 1 0 0 1 t).fun_add ((prod_vars_is_homogeneous (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := two_mul_I_ne_zero s
    have h2 := mutual_dependence_and_separation_1 s
    simp only [zero_add, one_add_one_eq_two, blm_100, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have finite_witnesses_for_derivation_defect_drop := deriv_eq_sum_of_weighted_sum O (A 2 (by norm_num)) fun d t => prod_vars_is_homogeneous (hG d) (hG' d) 1 1 0 1 t
  have analytic_subfield_condition := deriv_eq_sum_of_weighted_sum finite_witnesses_for_derivation_defect_drop (A 3 (by norm_num))
    (fun d t => ((prod_vars_is_homogeneous (hG d) (hG' d) 2 1 0 1 t).fun_add ((prod_vars_is_homogeneous (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using finite_witnesses_for_derivation_defect_drop 0, analytic_subfield_condition.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def thi_100 (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem ScaledLaurentMonomialData.thi_100 {a b : ℕ → ℂ → ℂ} (ha : ScaledLaurentMonomialData a 4) (hb : ScaledLaurentMonomialData b 4) : ScaledLaurentMonomialData (thi_100 a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.thi_100]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.thi_100]; ring

def gaussian_twist_jet (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem ScaledLaurentMonomialData.gaussian_twist_jet (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : ScaledLaurentMonomialData (gaussian_twist_jet h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have deformed_anticommutator := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have cubic_parameter_bound := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.gaussian_twist_jet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussian_twist_jet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (deformed_anticommutator.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussian_twist_jet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((deformed_anticommutator.const_mul 3).fun_mul (hf 1 x))).fun_add (cubic_parameter_bound.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussian_twist_jet]; push_cast; ring

end P
end PolynomialMatrix_4
