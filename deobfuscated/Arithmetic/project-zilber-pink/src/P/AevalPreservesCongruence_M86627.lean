import P.CoordinateMapMulVec_M08344
import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.ContDiffAtSmulFderivApply_M33808
import P.ExistsRightInverseMinorBound_M53158
import P.MatrixBoundsOfEntrywiseApprox_M70457
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.polynomial_differential_condition_15.T
open Matrix finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.K
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism TaggedMatrixPreservation coordinate_set_bound_1 GermExpressionBound determinant_product_equations rational_matrix_bound_2 matrix_sequence_congruence CompatibleLieEmbedding)
open polynomial_differentiation_condition_1 (AffineLieMorphism Span LieEndomorphismCompatibility)
open is_adjoint_weight_basis.Int_101 (matrix_condition_mono det_den_mul_1 germ_bound_of_dvd)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)

def IteratedIdealBounds (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def exists_column_submatrix_factorization (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * exists_column_submatrix_factorization C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem IteratedIdealBounds.p (q : IteratedIdealBounds C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem IteratedIdealBounds.matrix_evaluations_eq_on_domain (q : IteratedIdealBounds C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem IteratedIdealBounds.m (q : IteratedIdealBounds C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem IteratedIdealBounds.exi_145 (q : IteratedIdealBounds C s) (h : C' ≤ C := by omega) : IteratedIdealBounds C' s := fun i j _ => q.p i j le_rfl
theorem IteratedIdealBounds.valuation_of_directional_difference (q : IteratedIdealBounds C s) (a : ℕ) : IteratedIdealBounds C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem IteratedIdealBounds.exists_iterate_close_to_constant (q : IteratedIdealBounds C s) (q' : IteratedIdealBounds C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    IteratedIdealBounds C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem column_factorization_ideal_bounds : IteratedIdealBounds C (exists_column_submatrix_factorization C Y) := fun _ _ h => monotone_nat_of_le_succ (f := exists_column_submatrix_factorization C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * exists_column_submatrix_factorization C Y k + 2))) (Nat.succ_le_of_lt h)
theorem IteratedIdealBounds.finrank_le_sum_local_contributions (q : IteratedIdealBounds C s) (h : Y ≤ s 0) : ∀ k, exists_column_submatrix_factorization C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.finrank_le_sum_local_contributions h k; omega) le_rfl
theorem exists_shifted_power_bound (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (exists_column_submatrix_factorization C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [exists_column_submatrix_factorization]; push_cast; linarith [Nat.ceil_lt_add_one l]) (add_two_pow_le_pow (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (uniform_polynomial_relations t 7) (zero_le_one.trans u)
    rw [exists_column_submatrix_factorization, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' h_arg_14523 : Type} [Fintype κ] [Fintype κ'] [Fintype h_arg_14523] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → h_arg_14523 → ℂ}
theorem bounded_theta_add_mul {f : A → ℂ} (h : BoundedArithmeticTheta X B w f b) (z : BoundedAlgebraicInteger B' d) : BoundedArithmeticTheta X (B + B') w (fun x => d * f x) b :=
  (polynomial_differentiation_property _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem lie_factor_comp_bound (h : LieFactorIsomorphism X B d w w' a b) (z : BoundedAlgebraicInteger B' d') {B'' : ℝ} (l : B + B' ≤ B'') : LieFactorIsomorphism X B'' (d' * d) w w' a b :=
  ⟨fun i => bounded_arithmetic_theta_mono_congr_1 (bounded_theta_add_mul (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => bounded_arithmetic_theta_mono_congr_1 (bounded_theta_add_mul (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem lie_factor_isomorphism_mono (h : LieFactorIsomorphism X B d w w' a b) (l : B ≤ B') : LieFactorIsomorphism X B' d w w' a b :=
  ⟨fun i => bounded_arithmetic_theta_mono_congr_1 (h.1 i) l fun _ _ => rfl, fun i => bounded_arithmetic_theta_mono_congr_1 (h.2 i) l fun _ _ => rfl⟩
theorem lie_factor_iso_scale (h : LieFactorIsomorphism X B d w w' a b) (v0 : 0 < v) : LieFactorIsomorphism X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => bounded_arithmetic_theta_mono_congr_1 (polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => bounded_arithmetic_theta_mono_congr_1 (polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem lie_factor_isomorphism_smul (h : LieFactorIsomorphism X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    LieFactorIsomorphism X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => bounded_arithmetic_theta_mono_congr_1 ((polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => bounded_arithmetic_theta_mono_congr_1
    ((polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem mat_110 {f : A → ℂ} (h : BoundedArithmeticTheta X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, BoundedArithmeticTheta X B v' (fun x => d' * b x i ^ v) c) (z : BoundedAlgebraicInteger B d)
    (z' : BoundedAlgebraicInteger B d') (v0 : 0 < v) (v1 : 0 < v') : BoundedArithmeticTheta X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  bounded_arithmetic_theta_mono_congr_1 (bounded_theta_add_mul (weighted_family_bound_of_pos (ρ := 1) (d := d') h (fun i => bounded_arithmetic_theta_mono_congr_1 (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.IntegralLinearIndependence.mul (W.IntegralLinearIndependence.pow z v') (W.IntegralLinearIndependence.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem lie_factor_power_bound (h : LieFactorIsomorphism X B d w w' a b) (h' : LieFactorIsomorphism X B d' v v' b c) (z : BoundedAlgebraicInteger B d) (z' : BoundedAlgebraicInteger B d') (wei_121 : 0 < w) (tez_100 : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    LieFactorIsomorphism X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => mat_110 (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ bounded_arithmetic_theta_mono_congr_1 (mat_110 (h'.2 i) h.2 z' z tez_100 wei_121)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem bounded_complex_family_add_weighted (h : LieFactorIsomorphism X B d w w' a b) (d0 : d ≠ 0) (wei_121 : 0 < w) (constantZero_1 : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : bounded_complex_family B' (b x)) :
    bounded_complex_family (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) wei_121
  refine ⟨fun o => ?_, t, ne_zero_pow wei_121.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => scaled_correction_lift wei_121 constantZero_1 (by
    rw [mul_pow, e, mul_assoc]; exact scaled_algebraic_integer_bound (theta_bound_apply (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (theta_bound_apply (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow wei_121.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem bounded_complex_family_of_smul {z : κ → ℂ} (h : bounded_complex_family B (d • z)) : bounded_complex_family B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem bounded_family_smul {z : κ → ℂ} (h : bounded_complex_family B z) (d0 : d ≠ 0) : bounded_complex_family B (d • z) := bounded_complex_family_of_smul (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : IsHypersurfacePresentation} {t : Fin 2 → transform_compatible D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : complex_coordinate_condition D.n ℝ → Prop} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ}
theorem bounded_embedding_comp {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : valuative_differential_condition D) (a : bounded_presentation_embedding D₀ D ι N X)
    (b : bounded_presentation_embedding D E p N' X') : bounded_presentation_embedding D₀ E (p * ι) (N' * N) X' := by
  refine ⟨det_den_mul_1 b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => rational_action_mul p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => is_adjoint_weight_basis.Int_101.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (is_adjoint_weight_basis.Int_101.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := is_adjoint_weight_basis.Int_101.commute_of_centralizer s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem bounded_embedding_of_det_bound {α : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D α) (d : rational_matrix_bound_2 N α) (k : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X) : bounded_presentation_embedding D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (bounded_embedding_of_den_dvd h p e).2.2.2.2.2⟩
theorem den_mul_entry_dvd {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (projection_denominator_iff (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((projection_denominator_iff p).1 (h i l)) ((projection_denominator_iff p').1 (h' l j)))
theorem ordered_family_iso_mul {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : transform_compatible E.n ℚ} (h : E.OrderedFamilyIso D η) (i : E.OrderedFamilyIso E a) : E.OrderedFamilyIso D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.Ari_100.is_unit_det_of_ordered_family_iso i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (rational_action_mul η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def power_series_evaluation_condition (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (B : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ l, AffineLieMorphism D B (t 0) l ∧ aeval_eq_zero_iff_of_prime_relation l y = y ∧ GermExpressionBound D B y
theorem power_series_evaluation_condition.mono {y} (h : power_series_evaluation_condition D t B y) (l : B ≤ B') : power_series_evaluation_condition D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, matrix_condition_mono b.1.2.2 l⟩, b.2⟩, a.2.1, germ_bound_of_dvd a.2.2 l⟩
theorem power_series_evaluation_condition.aeval_preserves_congruence {y a} (h : power_series_evaluation_condition D t B y) (i : LieEndomorphismCompatibility D N a) (k : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    power_series_evaluation_condition D t B' (aeval_eq_zero_iff_of_prime_relation a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.Ari_100.is_unit_det_of_ordered_family_iso i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨is_adjoint_weight_basis.Int_101.ordered_family_iso_mul_1 i.1 b.1, (congrArg (· ∈ W.BoundedCentralizerWitness D) (show bifiltration_and_deriv_compatibility_of_over (a * α) = bifiltration_and_deriv_compatibility_of_over a * bifiltration_and_deriv_compatibility_of_over α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((polynomial_differentiation_condition_1.A.exists_generic_point_of_prime D).2.2.1 _ i.2.1).2.2 _ b.2.1), matrix_condition_mono (det_den_mul_1 i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← rational_action_mul, nonsing_inv_mul_cancel_right _ _ u, rational_action_mul, e'],
    germ_bound_of_dvd (is_adjoint_weight_basis.Int_101.germ_expression_bound_transform i.1 i.2.2 (is_adjoint_weight_basis.Int_101.inverse_height_bound i.1 k i.2.2) s) l'⟩
def PolynomialExpressionBound (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (M B K : ℕ) (P : complex_coordinate_condition D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.OrthogonalTripotentDecomposition M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, power_series_evaluation_condition D t B y → v y ≠ 0 → P y
theorem PolynomialExpressionBound.projective_point_condition_mono (h : PolynomialExpressionBound D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : PolynomialExpressionBound D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, orthogonal_decomposition_of_dvd b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem det_pow_mul_prod_det_eq (exists_integral_commutator_expansion : unit_valuation_locus_realization) {f g : complex_coordinate_condition D.n ℝ → ℂ} (h : D.DifferentiablePointGerm f) (h' : D.DifferentiablePointGerm g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (exists_integral_commutator_expansion D).1; let ⟨_, c⟩ := ex exists_integral_commutator_expansion b; let ⟨y, m, n⟩ := n
  (c.det_pow_mul_prod_det_eq h h' e).resolve_right fun o => n (o y m)
theorem PolynomialExpressionBound.eve_100 (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : PolynomialExpressionBound D t M B K P) (h' : PolynomialExpressionBound D t M B K' P') : PolynomialExpressionBound D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, tripotent_decomposition_mul f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (det_pow_mul_prod_det_eq exists_integral_commutator_expansion f.1.1 f'.1.1 n' o y m)
def GaloisRigidEquations (D : IsHypersurfacePresentation) (M w : ℕ) {r : ℕ} (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.OrthogonalTripotentDecomposition M w) z
theorem GaloisRigidEquations.iff (h : GaloisRigidEquations D M w z) (f) : D.OrthogonalTripotentDecomposition M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => tripotent_decomposition_congr (tripotent_decomposition_sum Finset.univ fun i _ => tripotent_decomposition_const_mul_1 (a i) (h.2.1 i)) e⟩
theorem coordinate_bound_antitone {S} (h : coordinate_set_bound_1 D M K S) (l : K' ≤ K) : coordinate_set_bound_1 D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem compatible_lie_embedding_mono {β lam} {H H' : ℝ} (h : CompatibleLieEmbedding D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : CompatibleLieEmbedding D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨coordinate_bound_antitone a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.IntegralLinearIndependence.mono (b.2.1 i) l', fun J => W.IntegralLinearIndependence.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem auxiliary_polynomial_germ {β cd} (c : ConvexCoordinateChart D β cd) {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) : D.DifferentiablePointGerm (exists_auxiliary_polynomial_degree_bound D β s) := by
  have : exists_auxiliary_polynomial_degree_bound D β s = ∑ τ : Equiv.Perm (Fin (differential_anticommutes_with_action D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · (τ i)) : Fin (differential_anticommutes_with_action D + 1) → _ → ℂ) i := funext fun y => by
    rw [exists_auxiliary_polynomial_degree_bound, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (period_comparison_family D).sum_mem fun τ _ => (period_comparison_family D).mul_mem (intCast_mem _ _) ((period_comparison_family D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.differentiable_germ_directional_derivative (h _) _]
open MvPolynomial W in
theorem compatible_level_of_nonvanishing {β cd y} (c : ConvexCoordinateChart D β cd) {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) (hy : y ∈ D.X) (h0 : exists_auxiliary_polynomial_degree_bound D β s y ≠ 0) : compatible_level_coordinates D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.det_pow_mul_prod_det_eq (auxiliary_polynomial_germ c h) (differentiable_germ_eval (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.directional_derivative_eval_eq_sum h P hx a).symm.trans ((c.directional_derivative_congr e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem compatible_level_coordinates_reindex (exists_integral_commutator_expansion : unit_valuation_locus_realization) {Δ} (h : TaggedMatrixPreservation D M w z Δ) : ∃ I : Fin (W.differential_anticommutes_with_action D + 1) → _, W.compatible_level_coordinates D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (exists_integral_commutator_expansion D).1; let ⟨_, c⟩ := ex exists_integral_commutator_expansion b
  (h.scalar_eq_zero_of_tangent_relation β b _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).imp fun I n => compatible_level_of_nonvanishing c (fun j => (h.exists_valuation_comparison_family (I j)).1.1) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients n

end finite_scale_index.polynomial_differential_condition_15.T
