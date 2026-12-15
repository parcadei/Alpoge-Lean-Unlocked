import P.PeriodUniformization_M31849
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.valuative_approximation
open Matrix NumberField
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap dot_killing_mul_vec_eq_trace_2 transpose_ad_mul_eq_neg_mul_ad scaled_mul_mem_filtration_transpose ad_neg_2)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem matrix_ext_of_eval_eq [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem valuation_matrix_mul [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem comp_mul_vec_eq_map_mul_vec [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem matrix_action_on_polynomial (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem matrix_map_one [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem sum_root_multiplicity_eq_degree (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem is_integral_trace [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem map_matrix_ad (x : complex_coordinate_condition n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem annihilator_condition_iff [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : complex_coordinate_condition n K} {i j : ℤ}
theorem fixed_or_fixed_iff_ad_eigenvalue : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem mem_lo_of_mem_wt_of_le (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem le_mul_of_difference_bound (V : Submodule K (complex_coordinate_condition n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem mem_of_weight_spaces_subset {c : ℕ} (z : IntegralMatrixRealization L c h) (V : Submodule K (complex_coordinate_condition n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : complex_coordinate_condition n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem intertwiner_maps_lower_weight_space {h₁ : complex_coordinate_condition m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := le_mul_of_difference_bound ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => mem_lo_of_mem_wt_of_le l (fixed_or_fixed_iff_ad_eigenvalue.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 b, mulVec_smul]))) a
theorem map_mem_weight_space (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (complex_coordinate_condition n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine le_mul_of_difference_bound V (fun j l y b => mem_lo_of_mem_wt_of_le l (fixed_or_fixed_iff_ad_eigenvalue.2 ?_)) a
  rw [← map_matrix_ad, ← comp_mul_vec_eq_map_mul_vec, fixed_or_fixed_iff_ad_eigenvalue.1 b]; exact funext fun k => by simp
theorem transport_operator_add {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) (a : complex_coordinate_condition n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_ext_of_eval_eq fun y => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap a, mulVec_neg]
theorem valuation_compatible_homogeneous (σ : K ≃+* K) {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) : z.map σ ∈ exists_common_valuation_denominator L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← map_matrix_ad, ← valuation_matrix_mul, ← valuation_matrix_mul, hz]
theorem spec {c : ℕ} (z : IntegralMatrixRealization L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (mem_of_weight_spaces_subset z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure LieBracketRetractConditions (L : IntegralLieBracket n) (L₁ : IntegralLieBracket m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : transform_compatible n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ exists_common_valuation_denominator L₁ K
  e : ε ∈ exists_common_valuation_denominator L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : transform_compatible n K} (p : LieBracketRetractConditions L L₁ J J' ε)
include p
theorem LieBracketRetractConditions.ad_map_eq_conjugate (y : complex_coordinate_condition m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, transport_operator_add p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem LieBracketRetractConditions.intertwines_adjoint_action (y : complex_coordinate_condition m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, transport_operator_add p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem LieBracketRetractConditions.scaled_mul_mem_filtration : Jᵀ * scaled_mul_mem_filtration L₁ K = scaled_mul_mem_filtration L K * J' := matrix_ext_of_eval_eq fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * finite_scale_index.scaled_mul_mem_filtration L₁ K) *ᵥ y = a ⬝ᵥ (finite_scale_index.scaled_mul_mem_filtration L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, p.f, Matrix.mul_assoc, p.intertwines_adjoint_action,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← transport_operator_add p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem LieBracketRetractConditions.map (σ : K ≃+* K) : LieBracketRetractConditions L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← valuation_matrix_mul, p.a], by rw [← valuation_matrix_mul, p.b], by rw [← valuation_matrix_mul, p.c], valuation_matrix_mul σ J J' ▸ valuation_compatible_homogeneous σ p.d, valuation_compatible_homogeneous σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← comp_mul_vec_eq_map_mul_vec, ← map_matrix_ad, ← map_matrix_ad, ← valuation_matrix_mul, ← valuation_matrix_mul, p.f]⟩
omit p

variable {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {a : complex_coordinate_condition n K} (k : Fin R.m)
theorem exists_smul_eq_projection (y : complex_coordinate_condition n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem matrix_ext_on_generators {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  matrix_ext_of_eval_eq fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := exists_smul_eq_projection R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem ad_mul_vec_eq_sum_root_projections (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := matrix_ext_of_eval_eq fun y => by
  obtain ⟨c, e⟩ := exists_smul_eq_projection R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.isolate_weight_component a m).2 k).1, smul_comm]
theorem root_projection_commutator (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := matrix_ext_on_generators R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.isolate_weight_component a m).1 b q, (R.proj_comp_smul_add k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.isolate_weight_component a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.proj_comp_smul_add j).2.2.1 k e, smul_zero, smul_zero]]
theorem projection_mul_self : R.π k * R.π k = R.π k := matrix_ext_of_eval_eq fun y => by
  obtain ⟨c, e⟩ := exists_smul_eq_projection R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.proj_comp_smul_add k).2.1]
theorem complement_projection_mem (y : complex_coordinate_condition n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem complement_mul_vec (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.proj_comp_smul_add k).2.2.2 a m, sub_zero]
theorem complement_sum_mul_projector_eq_zero : (1 - ∑ k, R.π k) * R.π k = 0 := matrix_ext_of_eval_eq fun y => by
  obtain ⟨c, e⟩ := exists_smul_eq_projection R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.proj_comp_smul_add k).2.2.1 j q) (by simp), (R.proj_comp_smul_add k).2.1, sub_self, smul_zero, zero_mulVec]
theorem projection_vanishes_on_other_weight (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (root_projection_commutator R k m)
  simp only [← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem exists_int_eq_coordinate {c : ℕ} (m : a ∈ T) (z : IntegralMatrixRealization L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.proj_comp_smul_add k).1 ((R.proj_comp_smul_add k).2.1.symm.trans (mem_of_weight_spaces_subset z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => projection_vanishes_on_other_weight R k m b (e j)) _))
theorem derivation_transform_involutive : R.polynomial_family_relation_of_det_bound (R.polynomial_family_relation_of_det_bound k) = k := R.inj _ _ fun a m => by rw [((R.isolate_weight_component a m).2 (R.polynomial_family_relation_of_det_bound k)).2, ((R.isolate_weight_component a m).2 k).2, neg_neg]
variable [CharZero K]
theorem projection_eq_zero_of_opposite_weights (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  le_mul_of_difference_bound (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => projection_vanishes_on_other_weight R k m b fun e => (R.proj_comp_smul_add k).1 ((R.proj_comp_smul_add k).2.1.symm.trans
    (le_mul_of_difference_bound (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => projection_vanishes_on_other_weight R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem map_coefficients_of_algebra_compatibility {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine matrix_ext_on_generators R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.isolate_weight_component _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.proj_comp_smul_add k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.proj_comp_smul_add k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.isolate_weight_component a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.proj_comp_smul_add j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem transpose_intertwines_killing_form : (R.π (R.polynomial_family_relation_of_det_bound k))ᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * R.π k := by
  have p : ∀ k, (R.π (R.polynomial_family_relation_of_det_bound k))ᵀ * scaled_mul_mem_filtration L K = (R.π (R.polynomial_family_relation_of_det_bound k))ᵀ * scaled_mul_mem_filtration L K * R.π k := fun k => map_coefficients_of_algebra_compatibility R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (scaled_mul_mem_filtration L K * _), ← transpose_ad_mul_eq_neg_mul_ad, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, ad_mul_vec_eq_sum_root_projections R _ m,
      ((R.isolate_weight_component a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.polynomial_family_relation_of_det_bound k))
  simp only [derivation_transform_involutive, transpose_mul, transpose_transpose, scaled_mul_mem_filtration_transpose] at this
  rw [this, p k, Matrix.mul_assoc]
theorem projector_mul_projector_eq (z : ε ∈ exists_common_valuation_denominator L K) : R.π k * ε * R.π k = R.π k * ε := (map_coefficients_of_algebra_compatibility R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, root_projection_commutator R k m, smul_mul_assoc]).symm
include R in
theorem mem_of_pairing_eq_zero (z : ε ∈ exists_common_valuation_denominator L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← projector_mul_projector_eq R k z, ← mulVec_mulVec, (R.proj_comp_smul_add k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem monomial_circuit_antitone {x : ι → K} (a : Ari_100 v r x) (l : r ≤ s) : Ari_100 v s x := fun i => (a i).trans l
theorem log_sup_difference_estimate {A : Matrix ι κ K} (a : SeparatingLevelCoordinates v r A) (l : r ≤ s) : SeparatingLevelCoordinates v s A := fun i j => (a i j).trans l
theorem arithmetic_family_sub_2 {x y : ι → K} (a : Ari_100 v r x) (b : Ari_100 v r y) : Ari_100 v r (x - y) := by
  rw [sub_eq_add_neg]; exact Ari_100.add a fun i => by simpa using b i
theorem separating_one_sub_sum [Fintype ι] {π : ι → transform_compatible n K} (l : 1 ≤ r) (a : ∀ i, SeparatingLevelCoordinates v r (π i)) : SeparatingLevelCoordinates v r (1 - ∑ i, π i) := fun i =>
  arithmetic_family_sub_2 (log_sup_difference_estimate separating_identity l i) fun j => by
    rw [Matrix.sum_apply]; exact log_sum_le_weighted_fibre_sum _ (one_pos.le.trans l) fun k _ => a k i j
theorem compare_approximate_root_translations {A : transform_compatible n K} (a : SeparatingLevelCoordinates v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := log_sum_le_weighted_fibre_sum _ l fun i _ => a i i
end
theorem isi_100 (l : IntegralFieldRealization) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem exists_quartic_decomposition (l : IntegralFieldRealization) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) (σ : ℂ ≃+* ℂ)
theorem one_le_mul_frobenius_valuation (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem separating_coordinates_map_residue {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r A) : SeparatingLevelCoordinates v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem map_admissible_matrix {n : ℕ} (g : growth_subalgebra n) : (admissible_polynomial_family_estimate l g).1.map v.κ = com_124 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem complexify_map_aut (A : Matrix ι κ ℚ) : (com_124 A).map σ = com_124 A := Matrix.ext fun i j => map_ratCast σ _
theorem map_eq_self_of_character_agreement {F : Equ_100} {A : Matrix ι κ ℂ} (a : matrix_defined_over_coordinates F A) (e : characters_agree_on_domain F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem separating_coordinates_map (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : inv_smul_labelled_row_array q A) (d : q ∣ q₁) (p : 0 < q₁) :
    SeparatingLevelCoordinates w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (valuation_condition_of_degree_bounds 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem mul_vec_mem_of_span {n : ℕ} {U : RootCorootAxioms n} {a : complex_coordinate_condition n ℂ} (h : a ∈ exists_uniform_bound_of_small_sq_integral U) : σ ∘ a ∈ exists_uniform_bound_of_small_sq_integral U :=
  L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem lie_bracket_retract_conditions {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) (z : ε ∈ exists_common_valuation_denominator D.L ℂ) : LieBracketRetractConditions D.L D₁.L b.J b.J' ε :=
  ⟨b.sec_103.1, b.sec_103.2.1, b.sec_103.2.2.1, b.sec_103.2.2.2.2.1, z, b.sec_103.2.2.2.2.2.2⟩
theorem map_projector_complement {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ} {R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)} {F : Equ_100} {q : ℕ} (r : ArithmeticProjectorData x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := matrix_ext_of_eval_eq fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← comp_mul_vec_eq_map_mul_vec, complement_mul_vec R (mul_vec_mem_of_span σ (complement_projection_mem R _))]
  rw [← this, matrix_action_on_polynomial, matrix_map_one, sum_root_multiplicity_eq_degree, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, complement_sum_mul_projector_eq_zero]
end finite_scale_index.finitary_prime_condition.valuative_approximation
