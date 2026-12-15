import P.MatrixWittCoordinates_M78864
import P.HomogeneousEliminationData_M34780
import Q.NormKroneckerEqMul_M85062
import Q.AdditionFormulaDerivatives_M63779
import Q.ArithmeticAction_M31110
import P.TruncateEqIffCoeffEq_M14500
import P.FiniteBoundOfDyadicEstimates_M89119
section

namespace ExplicitBounds_1.EffectiveSubspace_1
open MvPolynomial MultivariatePolynomial_2 MultivariatePolynomial_2.RationalSpecialization in
private theorem witt_matrix_family {n q c m l : ℕ} (h : RationalAdjointSpan_1.weighted_integral_gap_condition n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, WittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, le_support_weight (coordinate_order p i) (l * T) (MultivariatePolynomial_2.ev k (arithmeticAction_1 (B' b) (MultivariatePolynomial_2.exists_universal_support_polynomial p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_relation_of_card_lt (A := MultivariatePolynomial_2.Mat_100 n m) (C := Option (Fin q) × valuation_sequence_condition_2 p n m l c T)
    (k := k) (fun a => a.wt (vector_weight p)) (fun cc => norm_kronecker_eq_mul p n m l c T cc.2) hx0 hx1
    (by rw [kronecker_norm_eq_diagonal_sum]; simpa [paired_integrals_eq_diagonal] using hx)
    (fun cc a' => exists_invertible_matrix_of_embeddings p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => kronecker_norm_le_vector_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨map_pow_and_aeval_of_map_mul_right u, ⟨polynomial_solution_ne_zero hu0, solution_mem_supported u, ?_, fun b i => padic_subfield_transport (hsome b) i,
    fun b e i0 i => weighted_degree_of_evaluated_action (B' b) e i0 i (filtration_chain_estimate (hsome b) i),
    fun b e i0 => chart_relation_of_vanishing_sum (hsome b) e i0⟩, fun b i => filtration_chain_estimate (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (solution_mem_supported u) hd
  have height_linear_forms_le : ∀ i, a.wt (coordinate_order p i) ≤ (l + c) * T := fun i => by
    have := padic_subfield_transport hnone i (exists_map_of_aeval_eq_zero_iff a) (by rwa [one_matrix_action, eval_elimination_coordinate])
    rwa [weight_initial_term] at this
  rw [weight_initial_term, vector_weight_eq_sum_coordinate_orders]
  calc ∑ i, a.wt (coordinate_order p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => height_linear_forms_le i
    _ = n * ((l + c) * T) := by simp

end ExplicitBounds_1.EffectiveSubspace_1

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem weighted_homogeneous_subst {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_weighted_component {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := weighted_homogeneous_subst hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem weighted_component_support_subset (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def int_weight_mv_polynomial_complexity_filtration (w : σ → ℤ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_grade_iff_weighted_homogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (int_weight_mv_polynomial_complexity_filtration K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def multiplicity_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} : RelationTerm dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def relation_term_weight_1 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : RelationTerm dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem witt_chain_matrix_property (m N : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrix_witt_coordinates p K m N ChainMatrixConditions = MultivariatePolynomial_2.arithmeticAction_1 ChainMatrixConditions (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrix_witt_coordinates, MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.map_apply, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem witt_coefficient_of_weight_filtration (m N : ℕ) (l : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (int_weight_mv_polynomial_complexity_filtration K (multiplicity_weight p (dep := fun _ : Fin N => m + 1))) 1 m (exists_universal_support_polynomial p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_grade_iff_weighted_homogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem witt_matrix_coeff_is_weighted_homogeneous (m N : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : RelationTerm fun _ : Fin N => m + 1) :
    ((matrix_witt_coordinates p K m N ChainMatrixConditions v.1.1).coeff v.1.2).IsWeightedHomogeneous (multiplicity_weight p) (multiplicity_weight p v) := by
  have h := MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 (Φ := int_weight_mv_polynomial_complexity_filtration K (multiplicity_weight p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) ChainMatrixConditions
    (fun l => witt_coefficient_of_weight_filtration m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_grade_iff_weighted_homogeneous, one_mul] at h
  rw [witt_chain_matrix_property]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem witt_coefficient_condition_lift (m N : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (int_weight_mv_polynomial_complexity_filtration K (relation_term_weight_1 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_grade_iff_weighted_homogeneous, zero_mul]
  have h := isWeightedHomogeneous_X K (relation_term_weight_1 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [relation_term_weight_1] using h

omit [Fact (Nat.Prime p)] in
private theorem witt_coefficient_condition_coordinate (m N : ℕ) (i : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (int_weight_mv_polynomial_complexity_filtration K (relation_term_weight_1 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_grade_iff_weighted_homogeneous, one_mul]
  have h := isWeightedHomogeneous_X K (relation_term_weight_1 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [relation_term_weight_1, Fin.succ_ne_zero] using h

private theorem witt_coeff_weighted_homogeneous (m N : ℕ) (e : Fin N → ℕ) (v : RelationTerm fun _ : Fin N =>
    m + 1) :
    ((witt_monomial_lift p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (relation_term_weight_1 p) (multiplicity_weight p v) := by
  have h := ((witt_coefficient_condition_lift (K := K) (p := p) m N).pow (e v.1.1)).mul (witt_coefficient_condition_coordinate m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_grade_iff_weighted_homogeneous, mul_zero, zero_add, one_mul] at h
  exact h

private theorem witt_substitution_weighted_component (m N : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : Pol_101 K fun _ : Fin N => m + 1) :
    ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (weightedHomogeneousComponent (multiplicity_weight p) n R) =
      weightedHomogeneousComponent (multiplicity_weight p) n (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) R) :=
  aeval_weighted_component (witt_matrix_coeff_is_weighted_homogeneous m N ChainMatrixConditions) n R

private theorem weighted_component_witt_monomial (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : Pol_101 K fun _ : Fin N => m
    + 1) :
    ev K _ (witt_monomial_lift p K m N e) (weightedHomogeneousComponent (multiplicity_weight p) n R) =
      weightedHomogeneousComponent (relation_term_weight_1 p) n (ev K _ (witt_monomial_lift p K m N e) R) :=
  aeval_weighted_component (witt_coeff_weighted_homogeneous m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem eval_witt_matrix_coeff {S : Type} [CommRing S] [Algebra K S] (φ : (Pol_101 K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : Pol_101 K fun _ : Fin N => m + 1) :
    φ (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) Q) =
      MultivariatePolynomial_2.ev K (MultivariatePolynomial_2.arithmeticAction_1 ChainMatrixConditions z) (rename (fun v : RelationTerm (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [map_coordinate_eval, PolynomialIdentities_1.eval_reindex_relation_terms]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [witt_chain_matrix_property]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (Pol_101 K fun _ : Fin N => m + 1) →+* S)
    (MultivariatePolynomial_2.arithmeticAction_1 ChainMatrixConditions (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) l)) = _
  rw [MultivariatePolynomial_2.witt_map_action φ ChainMatrixConditions (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) l]
  refine MultivariatePolynomial_2.truncate_action_congr ChainMatrixConditions (fun i => MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem witt_auxiliary_support [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (MultivariatePolynomial_2.V N) K}
    (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      MultivariatePolynomial_2.ev K (MultivariatePolynomial_2.arithmeticAction_1 (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, exists_mvpolynomial_of_bivariate, hunit, hdvd⟩ := MultivariatePolynomial_2.exists_ratfunc_local_filtration (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact exists_mvpolynomial_of_bivariate _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have h_cont_42 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_loc_17559 : ∀ a, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (W a) := fun a j _ => by rw [h_cont_42, zero_mul]; exact exists_mvpolynomial_of_bivariate _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := MultivariatePolynomial_2.PolynomialReduction_6.addition_formula_derivatives (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (h_loc_17559 u)
    (by rw [h_cont_42, hu]) (fun i => h_loc_17559 _) (fun i => hunit _ (hy i)) (fun _ => MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion) hM
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => W (MultivariatePolynomial_2.arithmeticAction_1 (B' b) (fun i => u ^ e i * y i) i)) =
      MultivariatePolynomial_2.arithmeticAction_1 (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, MultivariatePolynomial_2.witt_map_action]
    congr 2
    funext i
    simp
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, ← MultivariatePolynomial_2.map_coordinate_eval φ] at key
  exact key

variable (m N) in
private def distinguished_relation_term : RelationTerm fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def observable_fiber_injective : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (Pol_101 K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = distinguished_relation_term m N then Polynomial.X else Polynomial.C (X v)

private theorem eval_distinguished_expansion (Q : Pol_101 K fun _ : Fin (N + 1) => m + 1) : (observable_fiber_injective K m N Q).eval (X (distinguished_relation_term m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [observable_fiber_injective]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, observable_fiber_injective, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem exponent_ge_of_pow_dvd {Q : Pol_101 K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ observable_fiber_injective K m N Q)
    {a : Mat_100 fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (distinguished_relation_term m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (distinguished_relation_term m N) ^ M * R.eval (X (distinguished_relation_term m N)) := by
    rw [← eval_distinguished_expansion Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (distinguished_relation_term m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev polynomial_index_type : Type := FractionRing (Pol_101 K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def split_last_variable_1 : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (polynomial_index_type K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (Pol_101 K fun _ : Fin (N + 1) => m + 1) (polynomial_index_type K m
      N))).comp
    (observable_fiber_injective K m N)

private theorem polynomial_lift_eq_map (Q : Pol_101 K fun _ : Fin (N + 1) => m + 1) :
    split_last_variable_1 K m N Q = (observable_fiber_injective K m N Q).map (algebraMap _ (polynomial_index_type K m N)) := rfl

private theorem exponent_ge_of_specialized_pow_dvd {Q : Pol_101 K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ split_last_variable_1 K m N Q) {a : Mat_100 fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (distinguished_relation_term m N) := by
  refine exponent_ge_of_pow_dvd ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (polynomial_index_type K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem distinguished_var_map : split_last_variable_1 K m N (X (distinguished_relation_term m N)) = Polynomial.X := by
  rw [polynomial_lift_eq_map, observable_fiber_injective, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem other_var_eval_zero_ne_zero {v : RelationTerm fun _ : Fin (N + 1) => m + 1} (wed_100 : v ≠ distinguished_relation_term m N) :
    (split_last_variable_1 K m N (X v)).eval 0 ≠ 0 := by
  rw [polynomial_lift_eq_map, observable_fiber_injective, aeval_X, ite_eq_right wed_100, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem universal_witt_constant_coeff {S : Type} [CommRing S] (φ : (Pol_101 K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem witt_auxiliary_rename [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : Pol_101 K fun _ : Fin N => m + 1}
    (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : RelationTerm (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : Mat_100 fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (distinguished_relation_term m N) := by
  refine exponent_ge_of_specialized_pow_dvd ?_ ha
  have h1 := eval_witt_matrix_coeff ((split_last_variable_1 K m N).comp (ev K _ (witt_monomial_lift p K m N e)))
    (fun i => WittVector.map (split_last_variable_1 K m N : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →+* (polynomial_index_type K m
        N)[X]) (witt_monomial_lift p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, ev_variable]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (split_last_variable_1 K m N : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →+* (polynomial_index_type K
      m N)[X]) (witt_monomial_lift p K m N e i)) =
      fun i => WittVector.map (split_last_variable_1 K m N : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →+* (polynomial_index_type K m
          N)[X]) (exists_universal_support_polynomial p _ K 0) ^ e i *
        WittVector.map (split_last_variable_1 K m N : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →+* (polynomial_index_type K m N)[X]) (exists_universal_support_polynomial
            p _ K i.succ) := by
    funext i
    simp only [witt_monomial_lift, map_mul, map_pow]
  rw [h1, h2]
  refine witt_auxiliary_support hP b he ?_ fun i => ?_
  · rw [universal_witt_constant_coeff]; exact distinguished_var_map
  · rw [universal_witt_constant_coeff]
    exact other_var_eval_zero_ne_zero fun h => Fin.succ_ne_zero i (congrArg (fun w : RelationTerm (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem multiplicity_weight_eq_multi_index_weight (a : Mat_100 fun _ : Fin N => m + 1) :
    Finsupp.weight (multiplicity_weight p) a = (PolynomialIdentities_1.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, multiplicity_weight, PolynomialIdentities_1.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem weight_eq_div_prime_pow (a : Mat_100 fun _ : Fin N => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (multiplicity_weight p) a : ℝ) / (p : ℝ) ^ m := by
  rw [PolynomialIdentities_1.weight_eq_head_add_sum, multiplicity_weight_eq_multi_index_weight, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem weight_map_domain (a : Mat_100 fun _ : Fin N => m + 1) :
    Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain fun v => v.1) = PolynomialIdentities_1.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [PolynomialIdentities_1.wt, Finsupp.weight_apply, MultivariatePolynomial_2.vector_weight_1]

private theorem map_domain_mem_rename_support {K : Type} [Field K] {R : Pol_101 K fun _ : Fin N => m + 1}
    {a : Mat_100 fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : RelationTerm (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : RelationTerm (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem prime_matrix_polynomial_identity : polynomial_relation_condition_128 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T ChainMatrixConditions _ hr hb hc' hm hT
  have hA := RationalAdjointSpan_1.finite_bound_of_dyadic_estimates N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := witt_matrix_family hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K ChainMatrixConditions
  obtain ⟨Q, rfl⟩ := PolynomialIdentities_1.scaled_pair_sum_move_iff hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (multiplicity_weight p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (multiplicity_weight p) n₀ Q, finrank_adjoin_le_card_of_galois_labels p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (multiplicity_weight p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [weight_eq_div_prime_pow, weight_eq_div_prime_pow, ha.2]
  · have h := hP.deg _ (map_domain_mem_rename_support ha₀)
    rw [weight_map_domain] at h
    rw [PolynomialIdentities_1.weight_eq_head_add_sum, div_le_iff₀ hq]
    calc (PolynomialIdentities_1.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [witt_substitution_weighted_component]
    refine mem_filtration_iff_support.2 fun a ha => ?_
    have hmem := map_domain_mem_rename_support (weighted_component_support_subset _ _ _ ha)
    rw [eval_witt_matrix_coeff (rename fun v : RelationTerm (fun _ : Fin N => m + 1) => v.1) (MultivariatePolynomial_2.exists_universal_support_polynomial p K)
      (fun i j hj => by simp only [MultivariatePolynomial_2.exists_universal_support_polynomial, WittVector.coeff_mk]; exact rename_X _ _) (ChainMatrixConditions
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [PolynomialIdentities_1.weighted_exponent_sum, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he torsion_points_modular_matrix_property
    rw [witt_substitution_weighted_component, weighted_component_witt_monomial, weighted_atlas_submodule, mem_restrictSupport_iff]
    intro a ha
    have ha' := weighted_component_support_subset _ _ _ ha
    obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero mul_vec_mem_kernel) ((torsion_points_modular_matrix_property i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (witt_auxiliary_rename hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (distinguished_relation_term m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ExplicitBounds_1.EffectiveSubspace_1
