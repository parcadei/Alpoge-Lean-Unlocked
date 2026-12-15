import P.RadicalModuleHypotheses_M20782
import P.EtaleEvalMemMinimalPrime_M94549
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1

namespace ValuedHypersurfaces
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem etale_eval_mem_minimal_prime (O : ValuationSubring L) (G : matrix_coordinate_polynomial s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : RelationTerm s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem coefficient_matrix_derivative_expansion (Y : Matrix (Fin n) (Fin n) L) (G : matrix_coordinate_polynomial s n L) (α : RelationTerm s n →₀ ℕ) :
    (transform_matrix_polynomial Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [transform_matrix_polynomial, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem coeff_matrix_action_derivation (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : matrix_coordinate_polynomial s n L)
    (γ : RelationTerm s n →₀ ℕ) : (matrix_action_on_polynomial g (derive_matrix_polynomial D F)).coeff γ =
      ∑ β ∈ F.support, (matrix_action_on_polynomial g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold derive_matrix_polynomial matrix_action_on_polynomial
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : matrix_coordinate_polynomial s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end ValuedHypersurfaces

theorem valuation_extension_of_local_hypothesis : adjoint_quadratic_local_valuation_hypothesis → valued_field_extension_condition_3 := by
  classical
  intro exists_subst_hom_preserving_constant s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : matrix_coordinate_polynomial s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (matrix_action_on_polynomial g.val P).coeff α ∈ O := fun P hP =>
    (exists_subst_hom_preserving_constant s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : RelationTerm s n →₀ ℕ, (matrix_action_on_polynomial g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := SmoothHypersurfaces_1.coordinate_norm_bound_1.exists_integral_left_inverse O (weighted_partial_coeff_matrix I (matrix_action_on_polynomial g.val F)) (fun q r => ValuedHypersurfaces.etale_eval_mem_minimal_prime O _ hG r.1 r.2 (I q)) hd
  have bounded_polynomial_projection : ∀ (D : Derivation k L L) (P : matrix_coordinate_polynomial s n L) (α : RelationTerm s n →₀ ℕ), (derive_matrix_polynomial D P).coeff α = D (P.coeff α) :=
    fun D P => ((exists_subst_hom_preserving_constant s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (derive_matrix_polynomial D (matrix_action_on_polynomial g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [bounded_polynomial_projection, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) =
      matrix_action_on_polynomial g.val (derive_matrix_polynomial D F) + transform_matrix_polynomial ((g⁻¹).val * g.val.map D) (matrix_action_on_polynomial g.val F) :=
    fun D => ((exists_subst_hom_preserving_constant s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (matrix_action_on_polynomial g.val (derive_matrix_polynomial D F)).coeff (I q) := fun D =>
    SmoothHypersurfaces_1.coordinate_norm_bound_1.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (matrix_action_on_polynomial g.val (derive_matrix_polynomial D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, ValuedHypersurfaces.coefficient_matrix_derivative_expansion] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (matrix_action_on_polynomial g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (matrix_action_on_polynomial g.val F)).coeff α * ∑ q, U r q * (matrix_action_on_polynomial g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (ValuedHypersurfaces.etale_eval_mem_minimal_prime O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← bounded_polynomial_projection, ch, MvPolynomial.coeff_add, ValuedHypersurfaces.coefficient_matrix_derivative_expansion]
    simp only [hy, ValuedHypersurfaces.coeff_matrix_action_derivation, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [matrix_action_on_polynomial]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := SmoothHypersurfaces_1.coordinate_norm_bound_1.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, ValuedHypersurfaces.coefficient_matrix_derivative_expansion] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [ValuedHypersurfaces.coefficient_matrix_derivative_expansion]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end ProjectiveVarieties_1
