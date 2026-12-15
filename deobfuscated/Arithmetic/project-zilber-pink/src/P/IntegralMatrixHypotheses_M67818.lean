import P.ExistsCompatibleLevelOperators_M83538
import P.DifferentialHeightData_M86513
import P.EvalTwoRelationOfAlgebraicCoefficients_M77925

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends ad_rat_cast)
variable {n m : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem map_matrix_ad {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext; simp [ad, Matrix.sum_apply]
theorem bounded_ratio_multiplier_of_joint_hypotheses {R : Type} [CommRing R] {g : transform_compatible n R}
    (h : ∀ i, g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g) : SurjectiveParabolicLieEndomorphism L g := fun x => by
  rw [pi_eq_sum_univ' x]
  simp only [finite_scale_index.L.ad_sum_1, finite_scale_index.L.ad_smul_of_comm_ring, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem map_ad_intertwining {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map f) := bounded_ratio_multiplier_of_joint_hypotheses fun i => by
  have e : f ∘ (Pi.single i 1 : complex_coordinate_condition n R) = Pi.single i 1 := funext fun j => by by_cases c : j = i <;> simp [c]
  have := congrArg (fun A : transform_compatible n R => A.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_matrix_ad] at this
  rwa [show f ∘ (g *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec g _), e] at this
theorem product_field_automorphism_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : transform_compatible n R} (h : ProductFieldAutomorphism L g) : ProductFieldAutomorphism L (g.map f) :=
  ⟨h.1.map f.mapMatrix, map_ad_intertwining f h.2⟩

omit [CharZero K] in
theorem intertwines_pow_1 {A : transform_compatible n K} {B : transform_compatible m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (i : ℕ) : W * A ^ i = B ^ i * W := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ', ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_mul_comm']
theorem intertwine_exp {A : transform_compatible n K} {B : transform_compatible m K} {W : Matrix (Fin m) (Fin n) K} (a : IsNilpotent A) (b : IsNilpotent B)
    (h : W * A = B * W) : W * exp A = exp B * W := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right i j) a), exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_left j i) b),
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, intertwines_pow_1 h]
theorem exp_nsmul_nilpotent {A : transform_compatible n K} (a : IsNilpotent A) (k : ℕ) : exp (k • A) = exp A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, exp_add_of_commute ((Commute.refl A).smul_left k) (a.smul k) a, ih, pow_succ]

def lie_bracket_space_2 (_ : IntegralLieBracket n) (K : Type) := complex_coordinate_condition n K
instance : NonUnitalNonAssocRing (lie_bracket_space_2 L K) :=
  { (inferInstance : AddCommGroup (complex_coordinate_condition n K)) with
    mul := fun x y => ad L K x *ᵥ y
    left_distrib := fun _ => mulVec_add _
    right_distrib := fun a b c => (congrArg (· *ᵥ c) (finite_scale_index.L.ad_add_3 a b)).trans (add_mulVec _ _ _)
    zero_mul := fun a => (congrArg (· *ᵥ a) finite_scale_index.L.ad_zero_2).trans (zero_mulVec _)
    mul_zero := fun _ => mulVec_zero _ }
instance : Module K (lie_bracket_space_2 L K) := inferInstanceAs (Module K (complex_coordinate_condition n K))
instance : Module ℚ (lie_bracket_space_2 L K) := inferInstanceAs (Module ℚ (complex_coordinate_condition n K))
theorem exp_ad_automorphism_of_nilpotent {x : complex_coordinate_condition n K} (h : IsNilpotent (ad L K x)) : ProductFieldAutomorphism L (exp (ad L K x)) := ⟨h.isUnit_exp, fun y => by
  have e : ∀ v, exp (ad L K x) *ᵥ v = exp (toLinAlgEquiv' (ad L K x)) v := fun v =>
    LinearMap.congr_fun (h.map_exp toLinAlgEquiv') v
  refine ext_iff_mulVec.2 fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, e]
  exact @Module.End.exp_mul_of_derivation K (lie_bracket_space_2 L K) _ _ _ ⟨fun c x y => (mulVec_smul (ad L K x) c y).symm⟩
    ⟨fun c x y => (congrArg (· *ᵥ y) (finite_scale_index.L.ad_smul_of_comm_ring c x)).trans (smul_mulVec _ _ _)⟩ _ (toLinAlgEquiv' (ad L K x))
    (fun a b => (finite_scale_index.L.exists_section_derivative_matrix x a b).trans (add_comm _ _)) (h.map toLinAlgEquiv') y z⟩

variable (L K) in
def U : Submonoid (transform_compatible n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
variable {u g s ε : transform_compatible n K} {x : complex_coordinate_condition n K}
theorem exp_ad_mem_of_nilpotent (h : IsNilpotent (ad L K x)) : exp (ad L K x) ∈ U L K := Submonoid.subset_closure ⟨x, h, rfl⟩
theorem unipotent_subgroup_induction {P : transform_compatible n K → Prop} (h1 : P 1) (h2 : ∀ x, IsNilpotent (ad L K x) → P (exp (ad L K x)))
    (h3 : ∀ a b, a ∈ U L K → b ∈ U L K → P a → P b → P (a * b)) (h : u ∈ U L K) : P u :=
  Submonoid.closure_induction (fun _ ⟨x, a, e⟩ => e ▸ h2 x a) h1 h3 h
theorem exists_right_inverse_mem_2 (h : u ∈ U L K) : ∃ v ∈ U L K, u * v = 1 :=
  unipotent_subgroup_induction (P := fun u => ∃ v ∈ U L K, u * v = 1) ⟨1, one_mem _, mul_one _⟩ (fun x a => ⟨_, exp_ad_mem_of_nilpotent (x := -x) (by
    rw [finite_scale_index.L.ad_neg_2]; exact a.neg), by rw [finite_scale_index.L.ad_neg_2]; exact a.exp_mul_exp_neg_self⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ =>
    ⟨w * v, mul_mem m' m, by rw [mul_assoc, ← mul_assoc b, e', one_mul, e]⟩) h
theorem group_mem_of_mul_mem (h : u ∈ U L K) (h' : g * u ∈ U L K) : g ∈ U L K :=
  let ⟨v, m, e⟩ := exists_right_inverse_mem_2 h; by simpa only [mul_assoc, e, mul_one] using mul_mem h' m
theorem map_mem_unipotent (f : K →+* K') (h : u ∈ U L K) : u.map f ∈ U L K' :=
  unipotent_subgroup_induction (P := fun u => f.mapMatrix u ∈ U L K') (by rw [map_one]; exact one_mem _) (fun x a => by
    have b := a.map f.mapMatrix
    rw [a.map_exp]
    rw [f.mapMatrix_apply, map_matrix_ad] at b ⊢
    exact exp_ad_mem_of_nilpotent b) (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) h
theorem exists_intertwining_element {W : Matrix (Fin m) (Fin n) K} {f : complex_coordinate_condition n K → complex_coordinate_condition m K} (e : ∀ x, IsNilpotent (ad L K x) →
    IsNilpotent (ad L' K (f x)) ∧ W * ad L K x = ad L' K (f x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  unipotent_subgroup_induction (P := fun u => ∃ v ∈ U L' K, W * u = v * W) ⟨1, one_mem _, by simp⟩ (fun x a => ⟨_, exp_ad_mem_of_nilpotent (e x a).1,
    intertwine_exp a (e x a).1 (e x a).2⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ => ⟨v * w, mul_mem m m', by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e', Matrix.mul_assoc]⟩) h
theorem exists_intertwiner_of_ad_equivariant {W : Matrix (Fin m) (Fin n) K} {S : Matrix (Fin n) (Fin m) K} (i : W * S = 1)
    (e : ∀ x, W * ad L K x = ad L' K (W *ᵥ x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  exists_intertwining_element (fun x ⟨k, a⟩ => ⟨⟨k, by
    rw [← Matrix.mul_one (_ ^ k), ← i, ← Matrix.mul_assoc, ← intertwines_pow_1 (e x), a, Matrix.mul_zero, Matrix.zero_mul]⟩, e x⟩) h
theorem central_matrix_commutes (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (h : u ∈ U L K) : ε * u = u * ε :=
  unipotent_subgroup_induction (P := fun u => ε * u = u * ε) (by simp) (fun x a => intertwine_exp a a (chain_matrix_conditions_iff_descends.1 c x))
    (fun a b _ _ e e' => by rw [← mul_assoc, e, mul_assoc, e', mul_assoc]) h
theorem exists_partial_action (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (i : ε * ε = ε) (h : u ∈ U L K) : ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε :=
  unipotent_subgroup_induction (P := fun u => ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε) ⟨1, one_mem _, rfl, mul_one _⟩ (fun x a => by
    have b : IsNilpotent (ad L K (ε *ᵥ x)) := by rw [ad_rat_cast c]; exact Commute.isNilpotent_mul_left (chain_matrix_conditions_iff_descends.1 c x) a
    refine ⟨_, exp_ad_mem_of_nilpotent b, (intertwine_exp b a ?_).trans (central_matrix_commutes c (exp_ad_mem_of_nilpotent a)).symm, (intertwine_exp b .zero ?_).trans (by rw [exp_zero, one_mul])⟩
    · rw [ad_rat_cast c, ← mul_assoc, i, chain_matrix_conditions_iff_descends.1 c]
    · rw [ad_rat_cast c, ← mul_assoc, sub_mul, i, one_mul, sub_self, zero_mul, zero_mul])
    (fun a b m _ ⟨v, v1, v2, v3⟩ ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ => ⟨v * w, mul_mem v1 tez_100, by
      rw [← mul_assoc, v2, central_matrix_commutes c m, mul_assoc, twm_100, ← mul_assoc, ← central_matrix_commutes c m, mul_assoc], by rw [← mul_assoc, v3, analytic_tensor_entry]⟩) h

theorem trace_form_det_ne_zero_of_rat (h : (scaled_mul_mem_filtration L ℚ).det ≠ 0) : (scaled_mul_mem_filtration L K).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration L S).det = ((scaled_mul_mem_filtration L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  rw [e] at h ⊢
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 h)
theorem paired_bounds_of_parity_reduction (h : (scaled_mul_mem_filtration L ℚ).det ≠ 0) {δ : transform_compatible n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  have u := (trace_form_det_ne_zero_of_rat (K := K) h).isUnit
  let φ : complex_coordinate_condition n K →ₗ[K] K := traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ finite_scale_index.L.matrix_to_derivation_polynomial L K
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = (ad L K x * δ).trace := ⟨(scaled_mul_mem_filtration L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun a b => ?_)⟩
  have := e (ad L K b *ᵥ a)
  rw [finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, finite_scale_index.L.ad_mul_vec_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, d, finite_scale_index.L.ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm

theorem exists_etale_factorization_1 (h : (scaled_mul_mem_filtration L ℚ).det ≠ 0) (h' : (scaled_mul_mem_filtration L' ℚ).det ≠ 0) {E : Matrix (Fin m) (Fin n) K} (r : E.rank = m)
    (e : ∀ x, E * ad L K x = ad L' K (E *ᵥ x) * E) : ∃ S : Matrix (Fin n) (Fin m) K, E * S = 1 ∧
      (∀ x, ad L K x * S = S * ad L' K (E *ᵥ x)) ∧ ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := by
  have u := (trace_form_det_ne_zero_of_rat (K := K) h).isUnit
  have u' := (isUnit_iff_isUnit_det _).2 (trace_form_det_ne_zero_of_rat (K := K) h').isUnit
  have sj : Function.Surjective E.mulVec := (LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun K).symm))
  obtain ⟨S, hS⟩ : ∃ S, scaled_mul_mem_filtration L K * S = Eᵀ * scaled_mul_mem_filtration L' K := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have a1 : ∀ x, ad L K x * S = S * ad L' K (E *ᵥ x) := fun x => by
    rw [← nonsing_inv_mul_cancel_left _ (ad L K x * S) u, ← nonsing_inv_mul_cancel_left _ (S * _) u, ← Matrix.mul_assoc (scaled_mul_mem_filtration L K),
      ← Matrix.mul_assoc (scaled_mul_mem_filtration L K), hS, ← neg_neg (scaled_mul_mem_filtration L K * _), ← finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad, Matrix.neg_mul, Matrix.mul_assoc (ad L K x)ᵀ, hS,
      ← Matrix.mul_assoc (ad L K x)ᵀ, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc Eᵀ, finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad, Matrix.mul_neg Eᵀ, neg_neg,
      Matrix.mul_assoc Eᵀ]
  have a2 : ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := fun a => ext_iff_mulVec.2 fun x => by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mulVec_mulVec, a1, ← mulVec_mulVec, finite_scale_index.L.ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  have c : E * S ∈ eval_two_relation_of_algebraic_coefficients L' K := chain_matrix_conditions_iff_descends.2 fun b => by
    obtain ⟨x, rfl⟩ := sj b
    rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
  refine ⟨S, u'.mul_left_cancel (finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun b a => ?_), a1, a2⟩
  obtain ⟨x, rfl⟩ := sj b
  have k := finite_scale_index.L.dot_killing_mul_vec_eq_trace_2 (L := L) x (S *ᵥ a)
  rw [mulVec_mulVec, hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, a2, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc E, ← ad_rat_cast c, ← finite_scale_index.L.dot_killing_mul_vec_eq_trace_2] at k
  rw [mul_one, k, mulVec_mulVec]

omit [CharZero K] in
theorem aeval_mul_vec_of_eigenvector_4 {μ : K} {v : complex_coordinate_condition n K} (h : s *ᵥ v = μ • v) (P : Polynomial K) : Polynomial.aeval s P *ᵥ v = P.eval μ • v := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, Polynomial.eval_add, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, h, mulVec_smul, e,
      Polynomial.eval_mul_X, mul_smul, smul_comm]
def IntegralMatrixHypotheses (s : transform_compatible n K) : Set K := {μ | ∃ v, v ≠ 0 ∧ s *ᵥ v = μ • v}
omit [CharZero K] in
theorem eval_eq_sum_bounded_exponents : (IntegralMatrixHypotheses s).Finite := (Module.End.finite_hasEigenvalue s.mulVecLin).subset fun _ ⟨_, a, b⟩ =>
  Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, a⟩
abbrev ideal_tuple_condition (s : transform_compatible n K) : Prop := ⨆ μ, Module.End.eigenspace s.mulVecLin μ = ⊤
omit [CharZero K] in
theorem eq_of_eq_on_eigenvectors (t : ideal_tuple_condition s) {W : Type} [AddCommGroup W] [Module K W] {f f' : complex_coordinate_condition n K →ₗ[K] W}
    (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → f v = f' v) (v : complex_coordinate_condition n K) : f v = f' v :=
  (show ⊤ ≤ LinearMap.eqLocus f f' from t.ge.trans (iSup_le fun μ v m => by
    by_cases z : v = 0
    exacts [z ▸ zero_mem _, h μ v z (Module.End.mem_eigenspace_iff.1 m)])) Submodule.mem_top
omit [CharZero K] in
theorem matrix_ext_of_eigenvectors (t : ideal_tuple_condition s) {A B : transform_compatible n K} (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → A *ᵥ v = B *ᵥ v) : A = B :=
  ext_iff_mulVec.2 (eq_of_eq_on_eigenvectors t (f := A.mulVecLin) (f' := B.mulVecLin) h)

theorem standard_subgroup_le {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) (Ψ) : growth_subalgebra.U H (⊤ : Subring K) Ψ ≤ U H.L K := by
  refine Submonoid.closure_le.2 ?_
  · rintro _ ⟨i, o, -, a, -, rfl⟩
    have c : ad H.L K (a • Pi.single i 1) ^ 3 = 0 := by
      rw [finite_scale_index.L.ad_smul_of_comm_ring, smul_pow, (σ.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).mem_of_coordinate_extension i o, smul_zero]
    refine Set.mem_of_eq_of_mem ?_ (exp_ad_mem_of_nilpotent ⟨3, c⟩)
    rw [exp_eq_sum c, finite_scale_index.L.ad_smul_of_comm_ring, growth_subalgebra.x, Ring.inverse_eq_inv, mul_smul, ← smul_pow]
    simp [Finset.sum_range_succ, ← Rat.cast_smul_eq_qsmul K]

variable [IsAlgClosed K] (homogeneous_triple_comparison : local_number_field_condition_2) (hk : (scaled_mul_mem_filtration L ℚ).det ≠ 0)
include homogeneous_triple_comparison hk
theorem tor (a : SurjectiveParabolicLieEndomorphism L s) (t : ideal_tuple_condition s) (φ : K → ℤ) (hφ : ∀ μ ∈ IntegralMatrixHypotheses s, ∀ ν ∈ IntegralMatrixHypotheses s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : transform_compatible n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_mul_vec_of_eigenvector_4 h (Lagrange.interpolate (eval_eq_sum_bounded_exponents (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (eval_eq_sum_bounded_exponents.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := paired_bounds_of_parity_reduction hk (δ := δ) (eq_of_eq_on_eigenvectors t (f := finite_scale_index.L.matrix_to_derivation_polynomial L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ finite_scale_index.L.matrix_to_derivation_polynomial L K) fun μ v o h => matrix_ext_of_eigenvectors t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.exists_integral_commutator_expansion, h, h', finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := homogeneous_triple_comparison n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(eval_eq_sum_bounded_exponents (s := s)).toFinset.image φ, matrix_ext_of_eigenvectors t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, aeval_mul_vec_of_eigenvector_4 (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (eval_eq_sum_bounded_exponents.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩

theorem exists_embedding_transcendental_image (a : SurjectiveParabolicLieEndomorphism L s) (t : ideal_tuple_condition s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ IntegralMatrixHypotheses s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have weighted_polynomial_degree : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' IntegralMatrixHypotheses s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (eval_eq_sum_bounded_exponents.preimage weighted_polynomial_degree.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (weighted_polynomial_degree.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ IntegralMatrixHypotheses s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ IntegralMatrixHypotheses s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := tor homogeneous_triple_comparison hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 matrix_submodule_bound_combined, fun x v o => ?_⟩
      rw [← mulVec_mulVec, integral_base_of_positive_level _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_ext_of_eigenvectors t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]

omit hk in
theorem standard_growth_le {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) : growth_subalgebra.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (standard_subgroup_le σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have weighted_polynomial_degree : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.exists_uniform_valuation_bound_of_is_algebraic ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : complex_coordinate_condition n K) := fun z i => by
      rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ IntegralMatrixHypotheses (H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := tor homogeneous_triple_comparison σ.scaled_mul_mem_filtration (growth_subalgebra.weight_action_is_lie_automorphism ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, weighted_polynomial_degree.extend_apply, weighted_polynomial_degree.extend_apply, weighted_polynomial_degree.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.exists_uniform_valuation_bound_of_is_algebraic ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, weighted_polynomial_degree.extend_apply]; rfl]

end finite_scale_index.RankedValueSpace.B
