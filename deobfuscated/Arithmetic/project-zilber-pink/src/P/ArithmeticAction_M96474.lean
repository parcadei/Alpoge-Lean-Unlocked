import P.ValuationIntCastLeOne_M82089
import P.PadicComplexValuation_M55511

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : IntegralLieBracket n} {a b c : Type}
theorem aeval_preserves_congruence [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem local_number_field_estimate [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem valuation_bound_of_canonical_data (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem map_scaled_filtration : (scaled_mul_mem_filtration L R).map f = scaled_mul_mem_filtration L S := by ext i j; simp [scaled_mul_mem_filtration]
theorem matrix_action_on_polynomial (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem local_matrix_mul_vec_mem : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem supported_monomial_degree_bound : (1 : transform_compatible n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem comp_sub_1 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem comp_add_pointwise (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem valuation_subring_smul (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem torsion_valuation_of_unit_order : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem valuation_eq_one_of_mem_inv (i : Fin n) : f ∘ (Pi.single i 1 : complex_coordinate_condition n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem polynomial_expression_bound_map_of_monomials (P : complex_coordinate_condition n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : complex_coordinate_condition n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem map_ad_intertwining {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map f) := polynomial_expression_bound_map_of_monomials _ (by simp [finite_scale_index.L.ad_zero_2]) (fun x y p q => by
    rw [mulVec_add, finite_scale_index.L.ad_add_3, finite_scale_index.L.ad_add_3, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, ← valuation_eq_one_of_mem_inv f, ← aeval_preserves_congruence, ← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, ← local_number_field_estimate, ← local_number_field_estimate, h]
theorem exists_ring_maps_with_nilpotent_images {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : transform_compatible n R} {N : transform_compatible m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem arithmeticAction_1 {A : transform_compatible n R} {μ : R} {y : complex_coordinate_condition n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem matrix_ext_of_eval_eq [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : IntegralLieBracket n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem sub_mem_of_equal_images {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem matrix_map_injective {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem mem_centralizer_pair_iff {S : Set (transform_compatible n K)} : g ∈ smooth_mollifier_commutator_deriv_bound S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem mem_centralizer_singleton_iff_1 {z : transform_compatible n K} : g ∈ smooth_mollifier_commutator_deriv_bound {z} ↔ z * g.1 = g.1 * z := by simp [mem_centralizer_pair_iff]
theorem mem_iff_fixed {x : complex_coordinate_condition n K} : g ∈ projection_sum_smul_eq_self x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem mem_weight_space_iff : g ∈ G L K ↔ SurjectiveParabolicLieEndomorphism L g.1 ∧ ∀ z ∈ exists_common_valuation_denominator L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.exi_104 g.mul_inv⟩⟩) mem_centralizer_pair_iff)
theorem valuation_compatible_homogeneous {z : transform_compatible n K} (h : z ∈ exists_common_valuation_denominator L K) : z.map f ∈ exists_common_valuation_denominator L K' := polynomial_expression_bound_map_of_monomials _ (by simp [finite_scale_index.L.ad_zero_2]) (fun x y p q => by
    rw [finite_scale_index.L.ad_add_3, mul_add, add_mul, p, q]) fun i t => by
  rw [finite_scale_index.L.ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, ← valuation_eq_one_of_mem_inv f, ← valuation_bound_of_canonical_data, ← local_number_field_estimate, ← local_number_field_estimate, h]
theorem mapped_matrix_commutes_with_denominators (f : K →+* K') {A : transform_compatible n K} (h : ∀ z ∈ exists_common_valuation_denominator L K, z * A = A * z) : ∀ z ∈ exists_common_valuation_denominator L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : transform_compatible n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, valuation_bound_of_canonical_data, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem map_mem_generated_group (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  mem_weight_space_iff.2 ⟨map_ad_intertwining f (mem_weight_space_iff.1 h).1, mapped_matrix_commutes_with_denominators f (mem_weight_space_iff.1 h).2⟩
theorem transport_operator_add {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) (a : complex_coordinate_condition n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_ext_of_eval_eq fun y => by
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← hz y, ← mulVec_mulVec, finite_scale_index.L.ad_mul_vec_eq_neg_swap y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem transpose_mul_eq_form_mul {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) : zᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * z := finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, transport_operator_add hz, transport_operator_add hz, hz x, mul_assoc]
theorem mem_weight_space_iff_ad_mul_vec_eq_smul {h y : complex_coordinate_condition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem mem_lo_of_mem_wt_of_le {h y : complex_coordinate_condition n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem weight_space_sup_induction {h : complex_coordinate_condition n K} {I : ℤ → Prop} (P : complex_coordinate_condition n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : complex_coordinate_condition n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem integral_realization_induction {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) (P : complex_coordinate_condition n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : complex_coordinate_condition n K) : P y := weight_space_sup_induction P z ad w (hz.ge Submodule.mem_top)
theorem exists_approx_of_decomposition_invariant {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  matrix_ext_of_eval_eq (integral_realization_induction hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem integral_matrix_realization_mono_2 {c c' : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) (hc : c ≤ c') : IntegralMatrixRealization L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem mul_vec_mem_weight_space {h y : complex_coordinate_condition n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [mem_weight_space_iff_ad_mul_vec_eq_smul, mem_weight_space_iff_ad_mul_vec_eq_smul, ← valuation_bound_of_canonical_data, ← aeval_preserves_congruence, ← map_intCast f, ← valuation_subring_smul]; exact ⟨sub_mem_of_equal_images f, congrArg _⟩
theorem intertwiner_maps_lower_weight_space {h y : complex_coordinate_condition n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  weight_space_sup_induction (f ∘ · ∈ lo L (f ∘ h) i) (by simp [torsion_valuation_of_unit_order]) (fun x y p q => by simpa only [comp_add_pointwise] using add_mem p q)
    (fun _ p _ q => mem_lo_of_mem_wt_of_le p ((mul_vec_mem_weight_space f).2 q)) m
theorem mul_vec_mem_weight {m : ℕ} {L' : IntegralLieBracket m} {A : Matrix (Fin m) (Fin n) K} {h y : complex_coordinate_condition n K} {h' : complex_coordinate_condition m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [mem_weight_space_iff_ad_mul_vec_eq_smul] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem intertwiner_maps_lower_filtration {m : ℕ} {L' : IntegralLieBracket m} {A : Matrix (Fin m) (Fin n) K} {h y : complex_coordinate_condition n K} {h' : complex_coordinate_condition m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  weight_space_sup_induction (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => mem_lo_of_mem_wt_of_le p (mul_vec_mem_weight e q)) p
theorem mul_vec_mem_of_weight_add {h x y : complex_coordinate_condition n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [mem_weight_space_iff_ad_mul_vec_eq_smul] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (finite_scale_index.L.ad_mul_vec_eq_commutator h x).symm, p, finite_scale_index.L.ad_smul_of_comm_ring, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem abs_le_one_of_is_integral {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := log_sum_le_weighted_fibre_sum (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (valuation_int_cast_le_one_5 v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def dependent_pair_germ_bound (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem aeval_integer_root_product (s : Finset ℤ) (μ : K) : aeval μ (dependent_pair_germ_bound s) = ∏ i ∈ s, (μ - i) := by simp [dependent_pair_germ_bound, map_prod]
theorem mem_sup_weights_of_annihilation (h : complex_coordinate_condition n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (dependent_pair_germ_bound s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [dependent_pair_germ_bound] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := dependent_pair_germ_bound s)
    have n0 : (dependent_pair_germ_bound s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, aeval_integer_root_product]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show dependent_pair_germ_bound (insert a s) = (X - C (a : ℚ)) * dependent_pair_germ_bound s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (dependent_pair_germ_bound s).eval (a : ℚ) • y = aeval (ad L K h) (dependent_pair_germ_bound s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (mem_weight_space_iff_ad_mul_vec_eq_smul.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show dependent_pair_germ_bound s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * dependent_pair_germ_bound s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem integral_realization_iff_aeval_zero {c : ℕ} {h : complex_coordinate_condition n K} : IntegralMatrixRealization L c h ↔ aeval (ad L K h) (dependent_pair_germ_bound (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => exists_approx_of_decomposition_invariant z fun i m y p => by
    rw [rat_aeval_mul_vec_of_eigenvector_1 (mem_weight_space_iff_ad_mul_vec_eq_smul.1 p), aeval_integer_root_product, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using mem_sup_weights_of_annihilation h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem aeval_matrix_map (A : transform_compatible n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : transform_compatible n K →+* transform_compatible n K').toRatAlgHom A p).symm
theorem integral_realization_comp_iff {c : ℕ} {h : complex_coordinate_condition n K} : IntegralMatrixRealization L c (f ∘ h) ↔ IntegralMatrixRealization L c h := by
  rw [integral_realization_iff_aeval_zero, integral_realization_iff_aeval_zero, ← valuation_bound_of_canonical_data, ← aeval_matrix_map, ← local_matrix_mul_vec_mem f]; exact ⟨matrix_map_injective f, congrArg (Matrix.map · f)⟩
theorem integral_realization_zero (c : ℕ) : IntegralMatrixRealization L c (0 : complex_coordinate_condition n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : complex_coordinate_condition n K)) (i := 0) (by simp) (mem_weight_space_iff_ad_mul_vec_eq_smul.2 (by simp [finite_scale_index.L.ad_zero_2]))
theorem exists_polynomial_on_weight_spaces {c : ℕ} {h : complex_coordinate_condition n K} (z : IntegralMatrixRealization L c h) {M : transform_compatible n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [arithmeticAction_1 (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [eq_zero_of_weight_outside_interval L z hi m]
theorem tor {c : ℕ} {x : complex_coordinate_condition n K} (z : IntegralMatrixRealization L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := exists_polynomial_on_weight_spaces z (fun _ _ => mem_weight_space_iff_ad_mul_vec_eq_smul.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := exists_polynomial_on_weight_spaces z (fun _ _ => mem_weight_space_iff_ad_mul_vec_eq_smul.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := exists_approx_of_decomposition_invariant z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, mem_weight_space_iff.2 ⟨show SurjectiveParabolicLieEndomorphism L (aeval (ad L K x) p) from integral_realization_induction z _ (by simp [finite_scale_index.L.ad_zero_2]) (fun x y p q => by
    rw [mulVec_add, finite_scale_index.L.ad_add_3, finite_scale_index.L.ad_add_3, mul_add, add_mul, p, q]) fun i _ a m => exists_approx_of_decomposition_invariant z fun j _ y m' => ?_,
    fun M m => exists_ring_maps_with_nilpotent_images (m x) p⟩, hp, fun M m => exists_ring_maps_with_nilpotent_images m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (mul_vec_mem_of_weight_add m m'), hp i a m, hp j y m', finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem arithmetic_bound_sq {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {c c' : ℕ} {b : ℝ} (ok : AffineRelationSystem L v c b) (hπ : ∀ i, SeparatingLevelCoordinates v b (R.π i)) {a : complex_coordinate_condition n K}
    (m : a ∈ T) (z : IntegralMatrixRealization L c' a) : Ari_100 v (b * b) a := by
  have exi_122 := one_pos.le.trans (valuation_lower_bound_of_relation v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := matrix_ext_of_eval_eq fun y => by
    have := (R.isolate_weight_component a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.isolate_weight_component a m).2 i).1, smul_comm]
  have p : SeparatingLevelCoordinates v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine log_sum_le_weighted_fibre_sum _ exi_122 fun i _ => ?_
    have := rat_aeval_mul_vec_of_eigenvector_1 ((R.isolate_weight_component a m).2 i).1 (dependent_pair_germ_bound (Finset.Icc (-c') c'))
    rw [integral_realization_iff_aeval_zero.1 z, zero_mulVec, aeval_integer_root_product, eq_comm, smul_eq_zero_iff_left (R.proj_comp_smul_add i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (valuation_int_cast_le_one_5 v t)).trans (hπ i j k)
  have q : Ari_100 v (1 * b) (scaled_mul_mem_filtration L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (scaled_mul_mem_filtration L K *ᵥ a), finite_scale_index.L.dot_killing_mul_vec_eq_trace_2]
    exact log_sum_le_weighted_fibre_sum _ (by positivity) fun i _ => (separating_coordinates_ad v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le exi_122 i i
  have r : SeparatingLevelCoordinates v 1 (scaled_mul_mem_filtration L K).adjugate := fun i j => by
    rw [← map_scaled_filtration (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact valuation_int_cast_le_one_5 v _
  intro i
  have s := r.exi_110 q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (valuation_nat_cast_le_one_1 v _)) exi_122)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s exi_122)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem quadratic_forms_eq_sum_embeddings {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem inv_padic_norm_eq_prime_pow (v : PadicComplexValuation l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, quadratic_forms_eq_sum_embeddings h]
theorem separating_coordinates_map_automorphism (v : PadicComplexValuation l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : inv_smul_labelled_row_array q A) (σ : ℂ ≃+* ℂ) :
    SeparatingLevelCoordinates v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := abs_le_one_of_is_integral (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← inv_padic_norm_eq_prime_pow v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end finite_scale_index.finitary_prime_condition.Adj_101
