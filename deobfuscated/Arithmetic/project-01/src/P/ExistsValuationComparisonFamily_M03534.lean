import P.EvalEqZeroOfMappedThetaVanishing_M85682

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.differential_field_condition_11
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : matrix_coordinate_polynomial s N A)
theorem tendsto_of_flat_valuation_transfer : matrix_action_on_polynomial 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : RelationTerm s N → matrix_coordinate_polynomial s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [matrix_action_on_polynomial, this, aeval_X_left_apply]
theorem mul : matrix_action_on_polynomial h (matrix_action_on_polynomial g F) = matrix_action_on_polynomial (g * h) F := by
  rw [matrix_action_on_polynomial, matrix_action_on_polynomial, matrix_action_on_polynomial, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem smooth_mollifier_commutator_deriv_bound (a : A) : matrix_action_on_polynomial g (C a * F) = C a * matrix_action_on_polynomial g F := by rw [matrix_action_on_polynomial, matrix_action_on_polynomial, map_mul, algHom_C, algebraMap_eq]
theorem mem_relation_monomials_iff {α : RelationTerm s N →₀ ℕ} : α ∈ relation_monomials s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [relation_monomials, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : RelationTerm s N) : ℕ := if q.1 = l then 1 else 0
theorem term_eq_of_weight_eq (l : Fin (s + 1)) (α : RelationTerm s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem matrix_degree_iff_weighted_homogeneous : matrix_polynomial_degree_bound d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (term_eq_of_weight_eq l α).trans (mem_relation_monomials_iff.1 (H (mem_support_iff.2 n)) l), fun H α n => mem_relation_monomials_iff.2 fun l => (term_eq_of_weight_eq l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem norm_sum_le_homogeneous_card (H : matrix_polynomial_degree_bound d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : matrix_polynomial_degree_bound d F) : matrix_polynomial_degree_bound d (matrix_action_on_polynomial g F) := matrix_degree_iff_weighted_homogeneous.2 fun l => by
  rw [matrix_action_on_polynomial, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← matrix_degree_iff_weighted_homogeneous.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem exists_polynomial_of_unit_derivative (a : A) (H : F.IsHomogeneous d) : matrix_action_on_polynomial (a • g) F = C (a ^ d) * matrix_action_on_polynomial g F := by
  have e : ∀ q : RelationTerm s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : matrix_coordinate_polynomial s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [matrix_action_on_polynomial, matrix_action_on_polynomial, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem integral_fraction_of_adjoin (H : F.IsHomogeneous d) : transform_matrix_polynomial 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, transform_matrix_polynomial]
  simp [Matrix.one_apply, apply_ite C]
theorem eval_two_relation_of_algebraic_coefficients (x : relation_monomials s N d → A) (α : relation_monomials s N d) : (sum_relation_monomials x).coeff α.1 = x α := by
  rw [sum_relation_monomials, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem matrix_coordinate_polynomial_of_nondegenerate (x : relation_monomials s N d → A) : matrix_polynomial_degree_bound d (sum_relation_monomials x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [sum_relation_monomials, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem exists_valuation_comparison_family (H : matrix_polynomial_degree_bound d F) : sum_relation_monomials (fun α : relation_monomials s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ relation_monomials s N d
  · exact eval_two_relation_of_algebraic_coefficients _ ⟨α, o⟩
  · have p : α ∉ (sum_relation_monomials fun α : relation_monomials s N d => F.coeff α.1).support := Finset.notMem_mono (matrix_coordinate_polynomial_of_nondegenerate fun α : relation_monomials s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem value_direct_sum_ge_log_card {δ δ₀ : matrix_coordinate_polynomial s N A → matrix_coordinate_polynomial s N A} (y : RelationTerm s N → matrix_coordinate_polynomial s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : matrix_coordinate_polynomial s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem prime_factors_at_chart (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (matrix_action_on_polynomial g F) = ∑ i, C (g i j) * matrix_action_on_polynomial g (pderiv (l, i) F) := by
  refine (value_direct_sum_ge_log_card F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * matrix_action_on_polynomial g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : matrix_coordinate_polynomial s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem exists_map_of_cone_preserving (f : A →+* B) : map f (matrix_action_on_polynomial g F) = matrix_action_on_polynomial (g.map f) (map f F) := by
  rw [matrix_action_on_polynomial, matrix_action_on_polynomial, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem map_linear_vector_field (f : A →+* B) : map f (transform_matrix_polynomial Y F) = transform_matrix_polynomial (Y.map f) (map f F) := by
  simp only [transform_matrix_polynomial, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem coordinate_measure (f : A →+* B) (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) : weighted_partial_coeff_matrix I (map f F) = (weighted_partial_coeff_matrix I F).map f := Matrix.ext fun q r => by
  simp only [weighted_partial_coeff_matrix, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem map_eval_coefficients (f : A →+* B) (φ : MvPolynomial (RelationTerm s N →₀ ℕ) ℤ) : coefficient_eval_hom (map f F) φ = f (coefficient_eval_hom F φ) := by
  rw [coefficient_eval_hom, coefficient_eval_hom, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) (q : Fin N × Fin N) : (transform_matrix_polynomial Y F).coeff (I q) = ∑ r, weighted_partial_coeff_matrix I F q r * Y r.1 r.2 := by
  simp only [transform_matrix_polynomial, weighted_partial_coeff_matrix, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem fg_adjoin_and_is_transcendence_basis (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : RelationTerm s N →₀ ℕ) : (matrix_action_on_polynomial g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := exists_map_of_cone_preserving (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show matrix_action_on_polynomial g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : transform_matrix_polynomial Y (matrix_action_on_polynomial g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * matrix_action_on_polynomial g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [prime_factors_at_chart, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * matrix_action_on_polynomial g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem coeff_add_2 : matrix_action_on_polynomial g (transform_matrix_polynomial Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * matrix_action_on_polynomial g (pderiv (l, i) F)) := by
  simp only [matrix_action_on_polynomial, transform_matrix_polynomial, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem bounded_polynomial_projection (α : RelationTerm s N →₀ ℕ) : (derive_matrix_polynomial D F).coeff α = D (F.coeff α) := by
  rw [derive_matrix_polynomial, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem add_residue_representatives (p q : matrix_coordinate_polynomial s N A) (α : RelationTerm s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem aev_100 {Δ : matrix_coordinate_polynomial s N A → matrix_coordinate_polynomial s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (matrix_action_on_polynomial g F) = matrix_action_on_polynomial g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrix_action_on_polynomial g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [add_residue_representatives, H, H, H, add_residue_representatives, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [add_residue_representatives, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have local_congruence_of_intertwining : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (local_congruence_of_intertwining _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := local_congruence_of_intertwining 0
  refine (value_direct_sum_ge_log_card F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : adjoint_quadratic_local_valuation_hypothesis := fun _ _ _ _ F =>
  ⟨tendsto_of_flat_valuation_transfer F, fun g h => mul g h F, fun a g => smooth_mollifier_commutator_deriv_bound g F a, fun _ H => ⟨fun g => hom g F H, fun a g => exists_polynomial_of_unit_derivative g F a (norm_sum_le_homogeneous_card H), integral_fraction_of_adjoin F (norm_sum_le_homogeneous_card H), exists_valuation_comparison_family F H⟩, fun _ x => ⟨matrix_coordinate_polynomial_of_nondegenerate x, eval_two_relation_of_algebraic_coefficients x⟩,
    fun _ _ f => ⟨fun g => exists_map_of_cone_preserving g F f, fun Y => map_linear_vector_field Y F f, coordinate_measure F f, map_eval_coefficients F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, coeff_add_2, Units.inv_mul_cancel_right], fun S g => fg_adjoin_and_is_transcendence_basis g F S, fun _ _ _ D => ⟨bounded_polynomial_projection F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [bounded_polynomial_projection, e, map_zero])),
      fun g => aev_100 g F D fun p => bounded_polynomial_projection p D, fun g => by rw [aev_100 g.val F D fun p => bounded_polynomial_projection p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end ProjectiveVarieties_1.differential_field_condition_11
