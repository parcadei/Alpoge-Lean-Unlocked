import Mathlib
import P.EquivariantDomainMap_M96860
import P.ExistsResidueSpecialization_M20525

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv Ari_100 exists_monic_division_degree_bound)
open Top.AbsoluteValueExtension
open Top (BoundedLieFiltration)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)


theorem aeval_mul_vec_of_eigenvector_7 {m : ℕ} {A : transform_compatible m ℂ} {z : complex_coordinate_condition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem valuation_pow_sub_pow_lt_one {p : ℕ} (v : Pad_200 p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine abs_add_lt v.nonarchimedean_sum_le_one_mul ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem iterate_frobenius_congruence_and_valuation {p : ℕ} (v : Pad_200 p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact abs_add_lt v.nonarchimedean_sum_le_one_mul ((v.fr _).2 t1) (valuation_pow_sub_pow_lt_one v t1 s1 h1 p)

theorem frobenius_pow_property {p : ℕ} (v : Pad_200 p) {f : ℕ} (pair_eq_code_of_equality : 0 < f) : frobenius_tensor_condition v f (v.σ ^ f) :=
  ⟨pair_eq_code_of_equality, fun a _ ha => (iterate_frobenius_congruence_and_valuation v f a ha).1⟩


theorem aeval_mul_vec_of_mul_vec_eq_smul_2 {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : transform_compatible m ℂ} {z : complex_coordinate_condition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem map_aeval_matrix_1 {m : ℕ} (M : transform_compatible m ℚ) (Q : ℚ[X]) : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval M Q) = aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses M) Q := by
  have h : ∀ N : transform_compatible m ℚ, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem eigenvector_of_field_action {m : ℕ} (δ₀ : transform_compatible m ℚ) {b : ℂ} (hb : b ∈ definable_coordinate_bounds δ₀) : ∃ z : complex_coordinate_condition m ℂ, z ≠ 0 ∧ integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem ad_smul_7 {n : ℕ} (L : IntegralLieBracket n) {R : Type} [CommRing R] (r : R) (v : complex_coordinate_condition n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_complex_embedding (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply, Matrix.map_apply]

theorem fixed_of_pointwise_stabilizer (D : IsHypersurfacePresentation) {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ derivation_residue_set 𝔱) {δ : transform_compatible D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    exists_positive_trace_ratio δ *ᵥ x = x := by
  have e : ∀ a, exists_positive_trace_ratio δ *ᵥ cartier_operator_of_perfect_field a = cartier_operator_of_perfect_field (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (cartier_operator_of_perfect_field '' (𝔱 : Set (complex_coordinate_condition D.n ℚ))) ≤ LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg cartier_operator_of_perfect_field (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem analytic_matrix_of_root_coordinate (D : IsHypersurfacePresentation) {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (h : RankedValueSpace.root_coordinate_condition_2 D 𝔱 x) : D.complex_matrix_function_condition x := by
  have le : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def tensor_stabilizer_fixed_field (τ : InvariantTensorStabilizer) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (exists_ring_realization_of_stabilizer τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem bounded_parameter_iff_le {k : BoundedLieFiltration} {τ : InvariantTensorStabilizer} : bou_100 k τ ↔ k ≤ tensor_stabilizer_fixed_field τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem card_minpoly_roots_le_matrix_size {m : ℕ} (δ₀ : transform_compatible m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem factorial_pow_fixes_spectrum {m : ℕ} (δ₀ : transform_compatible m ℚ) (σ : InvariantTensorStabilizer) : bou_100 (IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) (σ ^ m.factorial) := by
  refine bounded_parameter_iff_le.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := factorization_residue_coordinates σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact eve_101 (card_minpoly_roots_le_matrix_size δ₀) hS (by exact_mod_cast hb')


abbrev rational_matrix_spectrum {m : ℕ} (δ₀ : transform_compatible m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem mem_minpoly_finset_iff {m : ℕ} {δ₀ : transform_compatible m ℚ} {b : ℂ} : b ∈ rational_matrix_spectrum δ₀ ↔ b ∈ definable_coordinate_bounds δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def complex_matrix_polynomial {m : ℕ} (δ₀ : transform_compatible m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ rational_matrix_spectrum δ₀, (Polynomial.X - C (aeval b Q))

theorem eval_annihilating_polynomial_eq_zero {m : ℕ} (δ₀ : transform_compatible m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ Q)) (complex_matrix_polynomial δ₀ Q) = 0 := by
  set A := integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀
  set com_124 := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A com_124 = 0 := by
    rw [aeval_map_algebraMap, ← map_aeval_matrix_1, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : com_124.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : com_124.roots.Nodup := nodup_roots (hs.map)
  have e : com_124 = ∏ b ∈ rational_matrix_spectrum δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits com_124).eq_prod_roots_of_monic mon
  have exists_monic_division_degree_bound : com_124 ∣ (complex_matrix_polynomial δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, complex_matrix_polynomial, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := exists_monic_division_degree_bound
  rw [map_aeval_matrix_1, ← aeval_map_algebraMap ℂ (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem det_aeval_ne_zero_of_spectrum {m : ℕ} (δ₀ : transform_compatible m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ definable_coordinate_bounds δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ P)).det = 0 := by
    rw [show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := aeval_mul_vec_of_mul_vec_eq_smul_2 (K := ℂ) (show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (complex_matrix_polynomial δ₀ P)
  rw [eval_annihilating_polynomial_eq_zero δ₀ hs P, zero_mulVec] at e2
  have spe_100 : aeval (0 : ℂ) (complex_matrix_polynomial δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, complex_matrix_polynomial, eval_prod, Finset.prod_eq_zero_iff] at spe_100
  obtain ⟨b, hb, finite_prime_condition_of_max_valuation_diff⟩ := spe_100
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at finite_prime_condition_of_max_valuation_diff
  exact h b (mem_minpoly_finset_iff.1 hb) finite_prime_condition_of_max_valuation_diff


theorem polynomial_fixed_by_tensor_stabilizer {m : ℕ} (δ₀ : transform_compatible m ℚ) (Q : ℚ[X]) (σ : InvariantTensorStabilizer) : (complex_matrix_polynomial δ₀ Q).map (σ : ℂ →+* ℂ) = complex_matrix_polynomial δ₀ Q := by
  rw [complex_matrix_polynomial, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact mem_minpoly_finset_iff.2 (factorization_residue_coordinates σ (mem_minpoly_finset_iff.1 hb))
  · exact mem_minpoly_finset_iff.2 (factorization_residue_coordinates σ.symm (mem_minpoly_finset_iff.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [polynomial_intertwine_of_linear]

theorem exists_int_of_rational_integral {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem is_integral_aeval_of_spectrum {m : ℕ} (δ₀ : transform_compatible m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ definable_coordinate_bounds δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := complex_matrix_polynomial δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have root_pairing_integrality : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (mem_minpoly_finset_iff.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have submodule_comparison_of_finite_property : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := orthogonal_relation_expansion ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (polynomial_fixed_by_tensor_stabilizer δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have affine_lie_morphism_of_torsion_fixed : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := exists_int_of_rational_integral (submodule_comparison_of_finite_property n) (root_pairing_integrality n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, SurjectiveParabolicLieEndomorphism⟩ := lifts_and_natDegree_eq_and_monic affine_lie_morphism_of_torsion_fixed mon
  refine ⟨H, SurjectiveParabolicLieEndomorphism, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses : transform_compatible m ℚ → transform_compatible m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval (aeval δ₀ Q) H) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (map_aeval_matrix_1 _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses 0 := by rw [eval_annihilating_polynomial_eq_zero δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem rat_eq_zero_of_coprime_divisibility {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have eventually_distance_bound_of_rationality : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos eventually_distance_bound_of_rationality
  have h_loc_23187 : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [h_loc_23187]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have exists_monic_division_degree_bound : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (eventually_distance_bound_of_rationality.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have h_loc_17845 : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero exists_monic_division_degree_bound ne
    simp at this; omega
  rw [h_loc_17845, Int.cast_zero] at h_loc_23187
  exact (mul_eq_zero.1 h_loc_23187.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem eq_zero_of_all_coprime_congruences {n p : ℕ} (hp : p.Prime) {X : transform_compatible n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine rat_eq_zero_of_coprime_divisibility hp fun M M0 scaled_observable_family => ?_
  obtain ⟨j, A, e⟩ := h M M0 scaled_observable_family
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [pairing_condition_of_abs_det_le] using this

theorem equiv_zero_add {n p M : ℕ} {X Y : transform_compatible n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [pairing_condition_of_abs_det_le] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def rational_compatible_transform_condition {n : ℕ} (p : ℕ) (Y : transform_compatible n ℚ) : Prop := ∃ j : ℕ, ∃ Z : transform_compatible n ℤ, (p : ℚ) ^ j • Y = pairing_condition_of_abs_det_le Z

theorem products_equiv_zero {n p M : ℕ} {X Y : transform_compatible n ℚ} (hX : Eqv p M X 0) (hY : rational_compatible_transform_condition p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : transform_compatible n ℤ, pairing_condition_of_abs_det_le (B * C) = pairing_condition_of_abs_det_le B * pairing_condition_of_abs_det_le C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = pairing_condition_of_abs_det_le Z * ((M : ℚ) • pairing_condition_of_abs_det_le A) := by rw [eZ, eA]
      _ = (M : ℚ) • pairing_condition_of_abs_det_le (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • pairing_condition_of_abs_det_le A) * pairing_condition_of_abs_det_le Z := by rw [eA, eZ]
      _ = (M : ℚ) • pairing_condition_of_abs_det_le (A * Z) := by rw [hz, smul_mul_assoc]


theorem ad_add_1 {n : ℕ} (L : IntegralLieBracket n) {R : Type} [CommRing R] (v w : complex_coordinate_condition n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_int_cast_1 {n : ℕ} (L : IntegralLieBracket n) (b : complex_coordinate_condition n ℤ) : ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = pairing_condition_of_abs_det_le (ad L ℤ b) := by
  ext i j
  simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem residue_invariant_mul_vec {n : ℕ} (U : transform_compatible n ℤ) (b : complex_coordinate_condition n ℤ) : pairing_condition_of_abs_det_le U *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem integer_matrix_cast_mul {n : ℕ} (B C : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (B * C) = pairing_condition_of_abs_det_le B * pairing_condition_of_abs_det_le C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem exists_integral_coordinate_multiple {n : ℕ} (a : complex_coordinate_condition n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : complex_coordinate_condition n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem det_difference_equiv_zero {n p M : ℕ} {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice M A B) : Eqv p M (pairing_condition_of_abs_det_le A - pairing_condition_of_abs_det_le B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [pairing_condition_of_abs_det_le, Matrix.sub_apply]
  exact_mod_cast this

theorem congruent_zero_neg {n p M : ℕ} {X : transform_compatible n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [pairing_condition_of_abs_det_le]

theorem equiv_zero_sub {n p M : ℕ} {X Y : transform_compatible n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact equiv_zero_add hX (congruent_zero_neg hY)

theorem integral_at_prime_of_integer_matrix {n p : ℕ} (U : transform_compatible n ℤ) : rational_compatible_transform_condition p (pairing_condition_of_abs_det_le U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem integrality_of_level_one_congruence {n p : ℕ} {δ : transform_compatible n ℚ} {U : transform_compatible n ℤ} (h : Eqv p 1 δ (pairing_condition_of_abs_det_le U)) : rational_compatible_transform_condition p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [pairing_condition_of_abs_det_le]

theorem adjoint_congruent_zero {n : ℕ} (L : IntegralLieBracket n) {p M : ℕ} {E : transform_compatible n ℚ} (h : Eqv p M E 0) (b : complex_coordinate_condition n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← ad_smul_7, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, ad_smul_7, residue_invariant_mul_vec, ad_int_cast_1]

theorem adjoint_congruence_family {n p : ℕ} (hp : p.Prime) (L : IntegralLieBracket n) {δ : transform_compatible n ℚ} {u : ℕ → transform_compatible n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (pairing_condition_of_abs_det_le (u M)))
    (hu : ∀ M, 0 < M → ∀ a : complex_coordinate_condition n ℤ, ConjugatePeriodLattice M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have conjugate_matrix_action_bound : rational_compatible_transform_condition p δ := integrality_of_level_one_congruence (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : complex_coordinate_condition n ℤ, δ * ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) - ad L ℚ (δ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * δ = 0 := fun b => eq_zero_of_all_coprime_congruences hp fun M M0 scaled_observable_family => by
    have hE : Eqv p M (δ - pairing_condition_of_abs_det_le (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 scaled_observable_family; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = ad L ℚ ((δ - pairing_condition_of_abs_det_le (u M)) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) + ad L ℚ (pairing_condition_of_abs_det_le (u M) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := by
      rw [← ad_add_1, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) - ad L ℚ (δ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * δ =
        (pairing_condition_of_abs_det_le (u M) * ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) - ad L ℚ (pairing_condition_of_abs_det_le (u M) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * pairing_condition_of_abs_det_le (u M)) + (δ - pairing_condition_of_abs_det_le (u M)) * ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)
          - ad L ℚ (pairing_condition_of_abs_det_le (u M) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * (δ - pairing_condition_of_abs_det_le (u M)) - ad L ℚ ((δ - pairing_condition_of_abs_det_le (u M)) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (pairing_condition_of_abs_det_le (u M) * ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) - ad L ℚ (pairing_condition_of_abs_det_le (u M) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) * pairing_condition_of_abs_det_le (u M)) 0 := by
      rw [ad_int_cast_1, residue_invariant_mul_vec, ad_int_cast_1, ← integer_matrix_cast_mul, ← integer_matrix_cast_mul]
      exact det_difference_equiv_zero (hu M M0 b)
    refine equiv_zero_sub (equiv_zero_sub (equiv_zero_add t1 (products_equiv_zero hE ?_).2) (products_equiv_zero hE ?_).1)
      (products_equiv_zero (adjoint_congruent_zero L hE b) conjugate_matrix_action_bound).2
    · rw [ad_int_cast_1]; exact integral_at_prime_of_integer_matrix _
    · rw [residue_invariant_mul_vec, ad_int_cast_1]; exact integral_at_prime_of_integer_matrix _
  intro a
  obtain ⟨N, is_compatible_lie_extension, a', ha'⟩ := exists_integral_coordinate_multiple a
  have := hb a'
  rw [ha', ad_smul_7, mulVec_smul, ad_smul_7, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'))

theorem fixed_of_congruent_mul_vec {n p : ℕ} (hp : p.Prime) {δ : transform_compatible n ℚ} {u : ℕ → transform_compatible n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (pairing_condition_of_abs_det_le (u M))) (b : complex_coordinate_condition n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b := by
  funext i
  refine sub_eq_zero.1 (rat_eq_zero_of_coprime_divisibility hp fun M M0 scaled_observable_family => ?_)
  obtain ⟨j, A, e⟩ := he M M0 scaled_observable_family
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, residue_invariant_mul_vec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem ad_root_mul_vec_eq_zero (D : IsHypersurfacePresentation) {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (h : root_coordinate_condition_2 D 𝔱 x) {t : complex_coordinate_condition D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field t = 0 := by
  let f : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field t
      map_add' := fun y y' => by simp only [ad_add_1, add_mulVec]
      map_smul' := fun r y => by simp only [ad_smul_7, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : complex_coordinate_condition D.n ℚ, ad D.L ℝ (cartier_operator_of_perfect_field s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, cartier_operator_of_perfect_field, Matrix.sum_apply]
  have : Submodule.span ℝ (cartier_operator_of_perfect_field '' (𝔱 : Set (complex_coordinate_condition D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (cartier_operator_of_perfect_field s) *ᵥ cartier_operator_of_perfect_field t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem ad_cube_eq_neg_ad (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (block_mem_lie_algebra_iff x) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [ad_complex_embedding, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def complex_index (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem map_nat_cast_and_neg (k : ℤ) (hk : |k| ≤ 1) : complex_index (k : ℂ) = k ∧ complex_index (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [complex_index]

theorem abs_integral_parameter_le_one (s : ℂ) : |complex_index s| ≤ 1 := by
  unfold complex_index; split_ifs <;> norm_num

theorem exists_small_integer_of_imaginary_root {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem conjugate_eigenvector {m : ℕ} {A : transform_compatible m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : complex_coordinate_condition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem intermediate_field_of_matrix_bound {m : ℕ} (δ : transform_compatible m ℚ) : (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ).map (starRingEnd ℂ) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ := by
  ext i j; simp [integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses]

theorem conjugate_ad_eq_ad (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) : (ad D.L ℂ (block_mem_lie_algebra_iff x)).map (starRingEnd ℂ) = ad D.L ℂ (block_mem_lie_algebra_iff x) := by
  rw [ad_complex_embedding]; ext i j; simp

theorem inv_eq_conj_of_norm_one {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem eigenvector_of_field_restriction (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) {δ₀ : transform_compatible D.n ℚ} {projections_preserve_neg_eigenspace : ℂ[X]}
    (hP : D.complex_structure_intertwine x = aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀) projections_preserve_neg_eigenspace) {z : complex_coordinate_condition D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (complex_index (Complex.I * eval b projections_preserve_neg_eigenspace) : ℂ) • z ∧
      complex_index (Complex.I * eval (starRingEnd ℂ b) projections_preserve_neg_eigenspace) = -complex_index (Complex.I * eval b projections_preserve_neg_eigenspace) := by
  have ev : ∀ {w : complex_coordinate_condition D.n ℂ} {c : ℂ}, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ w = c • w → ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ w = eval c projections_preserve_neg_eigenspace • w := fun {w c} hw => by
    have := aeval_mul_vec_of_mul_vec_eq_smul_2 (K := ℂ) hw projections_preserve_neg_eigenspace
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have spe_100 : (eval b projections_preserve_neg_eigenspace) ^ 3 = -eval b projections_preserve_neg_eigenspace := by
    have := aeval_mul_vec_of_mul_vec_eq_smul_2 (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, ad_cube_eq_neg_ad D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, prime_condition_of_integral_matrix, hc⟩ := exists_small_integer_of_imaginary_root spe_100
  have analytic_action_of_algebraic_data : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have finite_prime_condition_of_max_valuation_diff := ev (conjugate_eigenvector (intermediate_field_of_matrix_bound δ₀) h)
  have integral_polynomial_hypothesis_of_aux_conditions := conjugate_eigenvector (conjugate_ad_eq_ad D x) e1
  have eval_zero_combination_eq_sq : eval (starRingEnd ℂ b) projections_preserve_neg_eigenspace = -eval b projections_preserve_neg_eigenspace := by
    rw [← hc]; exact smul_left_injective ℂ analytic_action_of_algebraic_data (finite_prime_condition_of_max_valuation_diff.symm.trans integral_polynomial_hypothesis_of_aux_conditions)
  refine ⟨?_, ?_⟩
  · rw [ad_smul_7, Matrix.smul_mulVec, e1, smul_smul, ← prime_condition_of_integral_matrix, (map_nat_cast_and_neg k hk).1]
  · rw [eval_zero_combination_eq_sq, mul_neg, ← prime_condition_of_integral_matrix, (map_nat_cast_and_neg k hk).1, (map_nat_cast_and_neg k hk).2]


theorem aeval_eigenpair {m : ℕ} {δ₀ ψ : transform_compatible m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : complex_coordinate_condition m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z) : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ definable_coordinate_bounds ψ := by
  have e1 : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ψ *ᵥ z = aeval b P • z := by rw [hψ, map_aeval_matrix_1]; exact aeval_mul_vec_of_mul_vec_eq_smul_2 h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := aeval_mul_vec_of_mul_vec_eq_smul_2 e1 (minpoly ℚ ψ)
  rw [← map_aeval_matrix_1, minpoly.aeval, show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (0 : transform_compatible m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem valuation_intermediate_field_condition_4 : even_theta_of_valuation_hypotheses := by
  classical
  intro _ integral_base_of_positive_level germ_polynomial_compatibility_laws sep h_arg_4930 fin good h_arg_13096 S ord D complexity_select_option
  obtain ⟨k, h_loc_8453, h_loc_11950⟩ := ord D complexity_select_option
  haveI := h_loc_8453
  obtain ⟨MonotoneOrbitBounds, h_arg_12240, h_loc_15795⟩ := exists_uniform_stabilizer_power k
  refine ⟨MonotoneOrbitBounds * D.n.factorial, (S.C D).ζ 3, mul_pos h_arg_12240 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf homogeneous_relation_matrix uniform_intermediate_valuation_condition_1 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨admissible_of_bounded_matrix_tests, hIn, hkx⟩ := (good D (S.C D)).2 x (analytic_matrix_of_root_coordinate D homogeneous_relation_matrix)
  haveI : FiniteDimensional ℚ admissible_of_bounded_matrix_tests := hIn.2.1
  have h_loc_1076 := (S.C D).wf _ x x u uniform_intermediate_valuation_condition_1
  rcases Nat.eq_zero_or_pos f with rfl | pair_eq_code_of_equality
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).GaloisLevelCompatibility (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x homogeneous_relation_matrix.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction_1], fun N _ i j => by simp⟩
    have h_le_3028 : (S.C D).GaloisLevelCompatibility (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at uniform_intermediate_valuation_condition_1; exact uniform_intermediate_valuation_condition_1
    obtain ⟨hf1, -⟩ := fin D (S.C D) admissible_of_bounded_matrix_tests x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_le_3028
    obtain ⟨j, A, e⟩ := det_difference_equiv_zero (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show pairing_condition_of_abs_det_le (1 : transform_compatible D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, exists_mvpolynomial_of_bivariate, projections_preserve_neg_eigenspace, hPc⟩ := sep D 𝔱 x homogeneous_relation_matrix
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := h_loc_11950 𝔱 x δ₀ homogeneous_relation_matrix hsep
  obtain ⟨-, -, h_loc_12976, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hsep.1.2.2)
  haveI : Finite (definable_coordinate_bounds δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : BoundedLieFiltration := k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ⊔ admissible_of_bounded_matrix_tests
  have h_loc_2999 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer InvariantTensorStabilizer ((S.C D).ζ 3)) hζ f
  have h_loc_20823 : bou_100 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : MonotoneOrbitBounds ∣ MonotoneOrbitBounds * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ MonotoneOrbitBounds * D.n.factorial).trans cf
    have h1 : bou_100 k τ := by
      show bou_100 k (v.σ ^ f); rw [hs, pow_mul]; exact (projection_sum_smul_eq_self k).pow_mem (h_loc_15795 v.σ) s
    have h2 : bou_100 (IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) τ := by
      show bou_100 _ (v.σ ^ f); rw [hs', pow_mul]; exact (projection_sum_smul_eq_self _).pow_mem (factorial_pow_fixes_spectrum δ₀ v.σ) s'
    exact bounded_parameter_iff_le.2 (sup_le (sup_le (bounded_parameter_iff_le.1 h1) (bounded_parameter_iff_le.1 h2)) (bounded_parameter_iff_le.1 (hkx τ u h_loc_2999 uniform_intermediate_valuation_condition_1)))
  let mk : InvariantTensorStabilizer → ℕ → transform_compatible D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).GaloisLevelCompatibility σ x x w then h.choose else 1
  have h_loc_20576 : ∀ σ, bou_100 k' σ → (S.C D).GaloisLevelCompatibility σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact uniform_intermediate_valuation_condition_1
    · have ex := (integral_base_of_positive_level D (S.C D) admissible_of_bounded_matrix_tests x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_loc_10163 : ∀ σ, (S.C D).GaloisLevelCompatibility σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact uniform_intermediate_valuation_condition_1
    · by_cases ex : ∃ w, (S.C D).GaloisLevelCompatibility σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_loc_4655 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => complex_index (Complex.I * eval b projections_preserve_neg_eigenspace)
  obtain ⟨P, hPb, hPe⟩ := h_arg_13096 D.n N δ₀ wt k' mk is_compatible_lie_extension hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀))
        (IntermediateField.subset_adjoin ℚ (definable_coordinate_bounds δ₀) hb)), h_loc_12976 b hb, abs_integral_parameter_le_one _, by
      obtain ⟨z, hz, hzb⟩ := eigenvector_of_field_action δ₀ hb
      show complex_index (Complex.I * eval b⁻¹ projections_preserve_neg_eigenspace) = -complex_index (Complex.I * eval b projections_preserve_neg_eigenspace)
      rw [inv_eq_conj_of_norm_one (h_loc_12976 b hb)]; exact (eigenvector_of_field_restriction D homogeneous_relation_matrix.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_arg_1799, hE⟩ := fin D (S.C D) admissible_of_bounded_matrix_tests x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_loc_20576 _ ((projection_sum_smul_eq_self k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_loc_20576 σ' hσ') (h_loc_20576 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_loc_20576 σ hσ)).2.2.2.1 M' M hM hd, E, h_arg_1799, fun σ hσ => ?_⟩
      rcases h_loc_10163 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : bou_100 k' w.σ := hw.exists_base_coordinates_of_galois_stable_line
      obtain ⟨ψ, hψ, h_loc_7902, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_loc_20576 _ hfw)
      obtain ⟨P', hP'⟩ := exists_mvpolynomial_of_bivariate ψ hψ
      obtain ⟨-, -, h_arg_13020, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 ψ hψ.1.1 hψ.2.1 (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_loc_7902 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := eigenvector_of_field_action δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eigenpair hP' hz hzb
      exact ⟨h_arg_13020 _ e2, hψs z _ _ hz (eigenvector_of_field_restriction D homogeneous_relation_matrix.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_loc_20823 (frobenius_pow_property v pair_eq_code_of_equality)
  rw [h_loc_4655] at hPe
  have hom := adjoint_congruence_family hp D.L hPe fun M M0 a => (h_loc_1076.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero_of_spectrum δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_loc_457, a', ha'⟩ := exists_integral_coordinate_multiple a
    have mt : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixed_of_congruent_mul_vec hp hPe a' fun M i M0 => germ_polynomial_compatibility_laws D (S.C D) τ x u uniform_intermediate_valuation_condition_1 a' (ad_root_mul_vec_eq_zero D homogeneous_relation_matrix mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_loc_457.ne') this
  obtain ⟨iso, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 _ hom det (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine is_integral_aeval_of_spectrum δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end finite_scale_index.has_prescribed_valuation_exponents
