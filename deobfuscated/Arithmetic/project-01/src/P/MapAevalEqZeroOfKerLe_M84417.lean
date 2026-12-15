import P.EvalEqZeroOfMappedThetaVanishing_M85682
noncomputable section
open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.block_matrix_data
variable {s N d : ℕ} {A : Type} [CommRing A]
def normalized_coordinate_ratio : matrix_coordinate_polynomial s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (is_polynomial_map N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem configuration_subgroup_chart (F : matrix_coordinate_polynomial s N A) (β : PairedCoordinateIndices s N d) : exists_ratio_generators d F β = (normalized_coordinate_ratio F).coeff β.1 := rfl
theorem normalized_coordinate_ratio_zero_row (i : Fin N) : normalized_coordinate_ratio (X (0, i) : matrix_coordinate_polynomial s N A) = C (X i) := aeval_X _ _
theorem normalized_coordinate_ratio_succ (l : Fin s) (i : Fin N) : normalized_coordinate_ratio (X (l.succ, i) : matrix_coordinate_polynomial s N A) = X (l, i) := aeval_X _ _
theorem normalized_ratio_const (a : A) : normalized_coordinate_ratio (C a : matrix_coordinate_polynomial s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : RelationTerm s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem exists_separating_vanishing_polynomial (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem definable_exists_bounded_degree (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem exists_exponent_decomposition (γ : RelationTerm s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem ex_eq_imp_eq_and_eq {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem coordinate_ratio_monomial (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : normalized_coordinate_ratio (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, normalized_coordinate_ratio_zero_row, normalized_coordinate_ratio_succ, normalized_ratio_const, exists_separating_vanishing_polynomial, definable_exists_bounded_degree,
    mul_assoc]
theorem eval_two_relation_of_algebraic_coefficients (F : matrix_coordinate_polynomial s N A) (β α) : ((normalized_coordinate_ratio F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := exists_exponent_decomposition γ
    rw [coordinate_ratio_monomial, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (ex_eq_imp_eq_and_eq h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (ex_eq_imp_eq_and_eq e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem dyadic_quadratic_valuation_bound {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ relation_monomials s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : matrix_coordinate_polynomial s N A} (h : matrix_polynomial_degree_bound d F) : (normalized_coordinate_ratio F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (dyadic_quadratic_valuation_bound (h (mem_support_iff.2 (eval_two_relation_of_algebraic_coefficients F β α ▸ hα)))).2
theorem map_aeval_eq_zero_of_ker_le {F : matrix_coordinate_polynomial s N A} (h : (normalized_coordinate_ratio F).IsHomogeneous (s * d)) (T : is_polynomial_map N A →ₐ[A] is_polynomial_map N A) (β) :
    T ((normalized_coordinate_ratio F).coeff β) ∈ Submodule.span A (Set.range fun β => T (exists_ratio_generators d F β)) := by
  by_cases z : (normalized_coordinate_ratio F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def zero_free_polydisc_iff_ring_bifiltration (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (is_polynomial_map N A) →ₐ[is_polynomial_map N A] MvPolynomial (Fin s × Fin N) (is_polynomial_map N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem translated_coeff_mem (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (is_polynomial_map N A)} {U : Submodule A (is_polynomial_map N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (zero_free_polydisc_iff_ring_bifiltration g Q).coeff β ∈ U := by
  rw [zero_free_polydisc_iff_ring_bifiltration, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem polynomial_action_inverse {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (is_polynomial_map N A)) : zero_free_polydisc_iff_ring_bifiltration h (zero_free_polydisc_iff_ring_bifiltration g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (zero_free_polydisc_iff_ring_bifiltration h).comp (zero_free_polydisc_iff_ring_bifiltration g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [zero_free_polydisc_iff_ring_bifiltration, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem polynomial_action_homogeneous (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (is_polynomial_map N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (zero_free_polydisc_iff_ring_bifiltration g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def exists_subst_hom_preserving_constant (g : Matrix (Fin N) (Fin N) A) : is_polynomial_map N A →ₐ[A] is_polynomial_map N A := aeval fun i => ∑ j, C (g i j) * X j
theorem normalized_ratio_map (g : Matrix (Fin N) (Fin N) A) (F : matrix_coordinate_polynomial s N A) : normalized_coordinate_ratio (matrix_action_on_polynomial g F) = zero_free_polydisc_iff_ring_bifiltration g (map (exists_subst_hom_preserving_constant g : is_polynomial_map N A →+* is_polynomial_map N A) (normalized_coordinate_ratio F)) := by
  unfold matrix_action_on_polynomial
  induction F using MvPolynomial.induction_on with
  | C a => simp [normalized_ratio_const, zero_free_polydisc_iff_ring_bifiltration, exists_subst_hom_preserving_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [normalized_coordinate_ratio_zero_row, normalized_coordinate_ratio_succ, normalized_ratio_const, zero_free_polydisc_iff_ring_bifiltration, exists_subst_hom_preserving_constant]
theorem deriv_eval_along_curve (F : matrix_coordinate_polynomial s N A) (i : Fin N) (β) : (normalized_coordinate_ratio (pderiv (0, i) F)).coeff β = pderiv i ((normalized_coordinate_ratio F).coeff β) := by
  ext α
  rw [eval_two_relation_of_algebraic_coefficients, coeff_pderiv, coeff_pderiv, eval_two_relation_of_algebraic_coefficients, exists_separating_vanishing_polynomial]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [exists_separating_vanishing_polynomial, definable_exists_bounded_degree, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem normalized_ratio_partial_coeff (F : matrix_coordinate_polynomial s N A) (l : Fin s) (i : Fin N) (β) :
    (normalized_coordinate_ratio (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (normalized_coordinate_ratio F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [eval_two_relation_of_algebraic_coefficients, coeff_pderiv, MvPolynomial.coeff_smul, eval_two_relation_of_algebraic_coefficients, definable_exists_bounded_degree, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [exists_separating_vanishing_polynomial, definable_exists_bounded_degree, Finsupp.single_apply]
theorem prime_specialization_of_uniformizer : arithmetic_valuation_hypothesis := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => eval_two_relation_of_algebraic_coefficients F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (dyadic_quadratic_valuation_bound (h (mem_support_iff.2 (eval_two_relation_of_algebraic_coefficients F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := exists_exponent_decomposition γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(dyadic_quadratic_valuation_bound h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [configuration_subgroup_chart, normalized_ratio_map]
    exact translated_coeff_mem _ (fun β => by rw [coeff_map]; exact map_aeval_eq_zero_of_ker_le (hom h) (exists_subst_hom_preserving_constant g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := translated_coeff_mem (g⁻¹).val (map_aeval_eq_zero_of_ker_le (F := matrix_action_on_polynomial g.val F) (d := d) (normalized_ratio_map g.val F ▸ polynomial_action_homogeneous _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [normalized_ratio_map, polynomial_action_inverse g.mul_inv, coeff_map] at this
  · simp only [configuration_subgroup_chart, transform_matrix_polynomial, arithmeticAction_1, Fin.sum_univ_succ, map_add, map_sum, map_mul, normalized_ratio_const, normalized_coordinate_ratio_zero_row, normalized_coordinate_ratio_succ, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, deriv_eval_along_curve,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [normalized_ratio_partial_coeff]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (map_aeval_eq_zero_of_ker_le (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end ProjectiveVarieties_1.block_matrix_data
