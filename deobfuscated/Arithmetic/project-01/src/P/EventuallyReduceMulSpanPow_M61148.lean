import P.ArithmeticFunctionFamily_M32806
import P.AlgebraicIndependentOfAdjoinEqTop_M09316

set_option autoImplicit false
namespace UniformBounds_1.PolynomialSpan
open MvPowerSeries Set
section
variable {k F K σ ι : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Fintype ι] (τ : F →ₐ[k] MvPowerSeries σ F) {U U' W : Set K} {s s' : MvPowerSeries σ K}
theorem mem_filtered_section_of_step (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : valuation_bound_of_derivation_stability τ u c ∈ FilteredRationalSection τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem co (u : ι → K) (c : ι → F) (α : σ →₀ ℕ) : coeff α (valuation_bound_of_derivation_stability τ u c) = ∑ i, u i * algebraMap F K (coeff α (τ (c i))) := by
  simp only [valuation_bound_of_derivation_stability, map_sum, coeff_C_mul, coeff_map]
theorem constant_mem_filtered_rational_section {u : K} (h : u ∈ U) : C u ∈ FilteredRationalSection τ U := by
  have := mem_filtered_section_of_step τ (fun _ : Unit => u) (fun _ => 1) fun _ => h
  rwa [valuation_bound_of_derivation_stability, Fintype.sum_unique, map_one, map_one, mul_one] at this
variable {τ}
theorem mul_mem_filtered_rational_section_1 (a : s ∈ FilteredRationalSection τ U) (b : s' ∈ FilteredRationalSection τ U') (h : ∀ u ∈ U, ∀ u' ∈ U', u * u' ∈ W) : s * s' ∈ FilteredRationalSection τ W := by
  obtain ⟨n, u, c, p, rfl⟩ := a
  obtain ⟨n', u', c', q, rfl⟩ := b
  refine (congrArg (· ∈ FilteredRationalSection τ W) ?_).mp (mem_filtered_section_of_step τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun i => h _ (p ⟨_, rfl⟩) _ (q ⟨_, rfl⟩))
  simp only [valuation_bound_of_derivation_stability, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
end

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {U : Submodule k K} {N : ℕ}
theorem exi_122 (n : U ≠ ⊥) : Box k k (U : Set K) N := by
  obtain ⟨u, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have l : LocalMatrixAlgebraData (Empty.elim : Empty → ℕ) (C u) 0 := local_matrix_algebra_const n
  exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Algebra.ofId k _, Empty.elim, 0, ⟨⟨scale_upper_bound.2, scale_upper_bound.1, fun i => i.elim⟩, constant_coeff_algebra_map_1, fun _ i => i.elim⟩, fun i => i.elim,
    C u, constant_mem_filtered_rational_section _ m, l⟩
theorem evr_100 [CharZero K] (b : Box k F (U : Set K) N) (j N' : ℕ) (h : N' ≤ j * N) : Box k F ((U ^ j :) : Set K) N' := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : LocalMatrixAlgebraData ω s γ := l
  obtain ⟨δ, d1, d2⟩ := algebraic_relation_of_cofinite_specializations (fun i => (w i).2) h
  have a : ∀ j, ∃ s ∈ FilteredRationalSection τ ((U ^ j :) : Set K), LocalMatrixAlgebraData ω s (j • γ) := fun j => by
    induction j with
    | zero => rw [zero_nsmul]; exact ⟨C 1, constant_mem_filtered_rational_section τ (Submodule.one_le.1 (pow_zero U).ge), local_matrix_algebra_const one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s', m', l'⟩ := ih
      rw [succ_nsmul, pow_succ]
      exact ⟨s' * s, mul_mem_filtered_rational_section_1 m' m fun _ a _ b => Submodule.mul_mem_mul a b, l'.mul l⟩
  obtain ⟨s', m', l'⟩ := low (S := FilteredRationalSection τ ((U ^ j :) : Set K)) (by
    rintro _ ⟨n, u, c, p, rfl⟩ i
    refine ⟨valuation_bound_of_derivation_stability τ u fun a => D i (c a), ⟨n, u, fun a => D i (c a), p, rfl⟩, fun α => ?_⟩
    rw [co, co, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [T.aev_100, map_mul, map_add, map_natCast, map_one, mul_left_comm]) d2 (a j)
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, δ, T, fun i => ⟨(w i).1, d1 i⟩, s', m', l'⟩
theorem blm_100 (b : Box k F (U : Set K) N) (c : K) (n : c ≠ 0) (U' : Set K) (h : ∀ u ∈ U, c * u ∈ U') : Box k F U' N := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  have l' := (local_matrix_algebra_const (ω := ω) n).mul (s' := s) (γ' := γ) l
  rw [zero_add] at l'
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, γ, T, w, C c * s, mul_mem_filtered_rational_section_1 (constant_mem_filtered_rational_section τ (mem_singleton c)) m fun _ e u q => by rw [mem_singleton_iff.1 e]; exact h u q, l'⟩

theorem scaled_ratio_mem_valuation_subring (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) : UniformBounds_1.number_field_analytic_bound_criterion := by
  intro k F K _ _ _ _ _ _ _ _ U N
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  refine ⟨exi_122, fun b => ⟨evr_100 b, blm_100 b, ?_⟩⟩
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : LocalMatrixAlgebraData ω s γ := l
  rintro F' _ _ _ _ _ _ U' ⟨σ', _, _, t', D', τ', ω', γ', T', w', _, ⟨n', u', c', p', rfl⟩, l'⟩
  obtain ⟨M, hM⟩ := exists_gt (Finsupp.weight ω' γ')
  have M0 : 0 < M := (Nat.zero_le _).trans_lt hM
  replace l' : LocalMatrixAlgebraData ω' (valuation_bound_of_derivation_stability τ' u' c') γ' := l'
  obtain ⟨n, u, c, p, rfl⟩ := m
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F'
  have fg : extension_valuation_condition k F' := extension_valuation_condition.trans T.fg T'.fg
  obtain ⟨E, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k F' fg (σ ⊕ σ') _ (is_transcendence_basis_tower T.tb T'.tb)).1
  obtain ⟨θ, Θ⟩ := (exists_unique_power_series_lift.1 k F' fg _ _ E exists_valuation_comparison_family).1
  have r := (rel k F F' _ σ' _ E D' .inr exists_valuation_comparison_family T'.toOrthogonalTripotentDecomposition (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])).1
  have e1 := power_series_map_of_derivations .inl (algebraMap F F') (τ := τ) (τ' := θ) (D := fun i => D i) (D' := fun i => E i) T.const Θ.const T.aev_100 Θ.aev_100 fun i => derivation_eq_on_transcendence_basis T.tb (D i) (E (.inl i)) fun j =>
    (exists_valuation_comparison_family.dual (.inl i) (.inl j)).trans (by
      rw [T.dual, apply_ite (algebraMap F F'), map_one, map_zero]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl)
  have e2 : ∀ α f, coeff (Finsupp.embDomain .inr α) (θ f) = coeff α (τ' f) := power_series_map_of_derivations .inr (RingHom.id F') (τ := τ') (τ' := θ) (D := fun i => D' i) (D' := fun i => E i) T'.const Θ.const T'.aev_100 Θ.aev_100 r
  choose q a x hx using fun i => Submodule.mem_span_set'.1 (p' ⟨i, rfl⟩)
  have L1 := l.exists_map_of_aeval_eq_zero_iff .inl (ω' := Sum.elim (fun i => M * ω i) ω') (t := valuation_bound_of_derivation_stability θ u fun i => algebraMap F F' (c i)) M0 (fun _ => rfl)
    (fun α => by
      rw [co, co]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, ← IsScalarTower.algebraMap_apply]) (by
      rintro β (i | i) h z y
      · exact (h ⟨i, rfl⟩).elim
      refine (y ((co _ _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))).elim
      rw [exists_computable_phase_bound (i := .inr i) (fun α => ?_) z, map_zero, mul_zero]
      rw [← Θ.aev_100, show E (.inr i) _ = 0 from (r i _).trans ((D' i).map_algebraMap (c b)), map_zero θ])
  have L2 := l'.exists_map_of_aeval_eq_zero_iff .inr (ω' := Sum.elim (fun i => M * ω i) ω') (t := valuation_bound_of_derivation_stability θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) fun b => algebraMap F F' (a b.1 b.2) * c' b.1) one_pos
    (fun i => (one_mul (ω' i)).symm) (fun α => by
      rw [co, co, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2, map_mul τ', τ'.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_left_comm, mul_assoc]) (by
      rintro β (i | i) h - -
      · exact (one_mul _).trans_lt (hM.trans_le (Nat.le_mul_of_pos_right M (w i).1))
      · exact (h ⟨i, rfl⟩).elim)
  refine ⟨σ ⊕ σ', inferInstance, inferInstance, _, E, θ, Sum.elim (fun i => M * ω i) ω', Finsupp.embDomain .inl γ + Finsupp.embDomain .inr γ', Θ, ?_, _,
    mul_mem_filtered_rational_section_1 (U := U) (U' := U') (mem_filtered_section_of_step θ u (fun i => algebraMap F F' (c i)) fun i => p ⟨i, rfl⟩)
      (mem_filtered_section_of_step θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) (fun b => algebraMap F F' (a b.1 b.2) * c' b.1) fun b => (x b.1 b.2).2) fun _ a _ b => Submodule.mul_mem_mul a b, L1.mul L2⟩
  rintro (i | i)
  · exact ⟨Nat.mul_pos M0 (w i).1, ((cont_diff_at_smul_fderiv_apply γ γ').1 i).trans (w i).2⟩
  · exact ⟨(w' i).1, ((cont_diff_at_smul_fderiv_apply γ γ').2 i).trans (w' i).2⟩
end UniformBounds_1.PolynomialSpan
