import P.ExistsLogHeightBoundAeval_M63374
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldValuations_2.Y
open IntermediateField Set Module UniformPoints_1.IntegralExtension_7.W UniformPoints_1.IntermediateFieldValuations_2.V
open Fintype (card)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype τ] {z : ι → K} {b φ : K} {c c' s : ℕ}

theorem adjoint_commutator_estimate {x : τ → K} (h : ∀ i, ∃ φ ≠ (0 : K), H k z c φ ∧ H k z c (φ * x i)) : ∃ φ ≠ (0 : K), H k z (card τ * c) φ ∧ ∀ i, H k z (card τ * c) (φ * x i) := by
  classical
  choose g symmetric_shear_conjugation g1 g2 using h
  have cont_diff_at_smul_fderiv_apply : ∑ _i : τ, c ≤ card τ * c := by rw [Finset.sum_const, smul_eq_mul]; rfl
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => symmetric_shear_conjugation i, (height_bound_prod _ fun i _ => g1 i).mono cont_diff_at_smul_fderiv_apply, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((height_bound_prod _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ i)).trans_le cont_diff_at_smul_fderiv_apply)
theorem height_bound_scaled_monomial (n : card τ ≤ s) {w : τ → K} (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) {e : ℕ} (x : τ → Fin (e + 1)) :
    H k z (s * c * e) ((∏ _o : τ, φ ^ e) * ∏ o, w o ^ (x o : ℕ)) := by
  rw [← Finset.prod_mul_distrib]
  refine (height_bound_prod _ (d := fun _ => c * e) fun o _ => ?_).mono (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ n)
  have := (ten_101 h (e - x o)).mul (ten_101 (hw o) (x o))
  rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
theorem primitive_extension_bound [CharZero k] (uniform_points_polynomial_bound_3 : UniformPoints_1.valuation_extension_condition_170) (hz : IsTranscendenceBasis k z) [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s)
    (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b) (n : card ι ≤ s) {ι' : Type} [Finite ι'] {x : ι' → K} (exists_nonarchimedean_product_approximation : adjoin k (range x) = ⊤) {l : τ → K}
    (padic_value_prime_zpow : card τ ≤ s + 1) (dep : ¬ AlgebraicIndependent k l) (base_change_morphism : φ ≠ 0) (h : H k z c φ) (hl : ∀ o, H k z c (φ * l o)) (hx : ∀ o, H k z c (φ * x o)) :
    ∃ P ≠ (0 : MvPolynomial τ k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + (s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval l P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  obtain ⟨R, m, r, y, lR, yx, h_loc_19286, e1, e2⟩ := ValuationIntegrality_7.W.is_transcendence_basis_sum_elim x exists_nonarchimedean_product_approximation (hz.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype ι)) (l ∘ (Fintype.equivFin τ).symm)
    (mt (algebraicIndependent_equiv _).1 dep)
  have lR : ∀ i, l i ∈ R := fun i => by simpa using lR (Fintype.equivFin τ i)
  have ist_101 : LinearIndependent k fun α : τ → Fin (e + 1) => (⟨∏ i, l i ^ (α i : ℕ), prod_mem fun i _ => pow_mem (lR i) _⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap
    (ValuationIntegrality_7.W.box l e fun A d v => by_contra fun exists_preimage_of_mem_degree_zero => q A exists_preimage_of_mem_degree_zero (d.trans (Nat.mul_le_mul_right e padic_value_prime_zpow)) v)
  have p0 : ∀ (σ : Type) [Fintype σ], ∏ _o : σ, φ ^ e ≠ 0 := fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ base_change_morphism
  have li := (linearIndependent_smul ist_101 (ValuationIntegrality_7.W.box y e fun A _ v => h_loc_19286 (v.trans (map_zero _).symm))).map'
    (LinearMap.mulLeft k ((∏ _o : τ, φ ^ e) * ∏ _o : Fin m, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero (p0 _) (p0 _))))
  have := card_independent_le uniform_points_polynomial_bound_3 hz.1 hs top hb li (c := (s + 1) * c * e + (s + 1) * c * e) fun x => by
    have := (height_bound_scaled_monomial padic_value_prime_zpow h hl x.1).mul (height_bound_scaled_monomial (w := y) (s := s + 1) (by rw [Fintype.card_fin]; omega) h (fun o => by obtain ⟨i, e⟩ := yx o; exact e ▸ hx i) x.2)
    rwa [mul_mul_mul_comm] at this
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_right e.succ_pos (show card ι + 1 ≤ card τ + m by omega)).trans this
  have evr_100 : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right evr_100 n))
  omega
theorem exists_finite_bihomogeneous_relations [CharZero k] {Ω μ ν : Type} [Field Ω] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Finite μ] [Finite ν] {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {e : μ → Ω} (cartan_sum_bracket_generators : adjoin k (range e) = ⊤) {g : ν → K} (tg : adjoin Ω (range g) = ⊤) : ∃ (d : ℕ) (u : Fin d → K) (θ : K), (∀ i, u i ∈ range g) ∧ IsTranscendenceBasis Ω u ∧
      θ ∈ Submodule.span k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ∧ adjoin k (range fun o : Option (τ ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω K ∘ t) u)) = ⊤ := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin Ω (range g)) K := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, tg.ge trivial⟩ : adjoin Ω (range g)))⟩
  obtain ⟨d, u, invariant_form_functional, hu⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range g) ∧ IsTranscendenceBasis Ω y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range g)
    have := ((finite_range g).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have := (UniformBounds_1.is_transcendence_basis_tower ht hu).isAlgebraic_field
  have tt : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) = ⊤ := top_unique fun x _ => by
    have : x ∈ adjoin Ω (range g) := tg.ge trivial
    induction this using adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r => exact (adjoin_le_iff (T := (adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g))).comap (IsScalarTower.toAlgHom k Ω K))).2 (by
        rintro _ ⟨i, rfl⟩; exact subset_adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ⟨.inl i, rfl⟩) (cartan_sum_bracket_generators.ge trivial)
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  obtain ⟨t1, _⟩ := adjoin_top_and_finite_dimensional (adjoin k (range (Sum.elim (algebraMap Ω K ∘ t) u))) (finite_range _) tt
  obtain ⟨θ, m, t2⟩ := linear_dependence_of_minpoly_degree_bound _ t1
  refine ⟨d, u, θ, invariant_form_functional, hu, m, ?_⟩
  have matrix_submodule_bound_combined : adjoin k (insert θ (range (Sum.elim (algebraMap Ω K ∘ t) u))) = ⊤ := by rw [← union_singleton, ← adjoin_adjoin_left, t2, restrictScalars_top]
  rw [Option.range_eq]
  exact matrix_submodule_bound_combined
theorem norm_sq_mul_pow_le_sum_of_squares {s c : ℕ} (hc : c = (s + s * s + (s + 1)) * (s * s + s + 1)) :
    s + (s + 1) * (s * ((s + 1) * c + (s + 1) * c + (s * s + s) * s + 1) ^ s) ≤ W.AdicFiberLiftingHypotheses 7 (100 ^ 2) s := by
  have h : W.has_normalized_inverse_data 7 5 s ((s + 1) * c) := hc ▸ .mul (.resolution_step_of_smooth .measure_singleton_eq_zero) (.mul (.add (.add .measure_singleton_eq_zero (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero)) (.resolution_step_of_smooth .measure_singleton_eq_zero)) (.resolution_step_of_smooth (.add (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero) .measure_singleton_eq_zero)))
  exact W.has_normalized_inverse_data.mono (j := 12) (.add .measure_singleton_eq_zero (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) (.mul .measure_singleton_eq_zero (.pow (.resolution_step_of_smooth (.add (.add h h) (.mul (.add (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero) .measure_singleton_eq_zero) .measure_singleton_eq_zero))) .measure_singleton_eq_zero))))
end UniformPoints_1.IntermediateFieldValuations_2.Y
