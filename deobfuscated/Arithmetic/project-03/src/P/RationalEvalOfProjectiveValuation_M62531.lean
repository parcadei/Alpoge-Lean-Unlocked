module
public import P.FrobeniusSubstitutionBound_M19839
public import P.ExistsBasisOfSpanningFamily_M10650

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem mul_mem_and_residue_eq_smul {c : F} {u : L} (hc : R.induced_real_valuation (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.exists_surjective_residue_map_1 (algebraMap F L c * u) = R.constant_growth_data (algebraMap F k c) • R.exists_surjective_residue_map_1 u := by
  have h_loc_17032 : algebraMap F L c ∈ R.W := mem_iff_valuation_le_one.mpr hc
  refine ⟨mul_mem h_loc_17032 hu, ?_⟩
  rw [reduction_mul_of_le_one h_loc_17032 hu, IsScalarTower.algebraMap_apply F k L, constant_growth_compatible, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem constant_growth_map_one : R.constant_growth_data 1 = 1 := by
  apply (algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility).injective
  rw [← constant_growth_compatible, map_one, map_one, prime_local_projector_one]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem constant_growth_map_zero : R.constant_growth_data 0 = 0 := by
  apply (algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility).injective
  rw [← constant_growth_compatible, map_zero, map_zero, residue_mul_eq_zero]

theorem residue_independent_expansion {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.ResidueIndependentFamily u)
    {constantZero_1 : L} (hB0 : R.induced_real_valuation constantZero_1 = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, constantZero_1 * g a = ∑ q, algebraMap F L (w a q) * u q)
    (wed_100 : ∀ a q, R.induced_real_valuation (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (blo_104 : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.ResidueIndependentFamily g := by
  have h_mem_1381 : constantZero_1 ∈ R.W := mem_iff_valuation_le_one.mpr hB0.le
  have h_ne_zero_14 : constantZero_1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have h_loc_5629 : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (mul_mem_and_residue_eq_smul (wed_100 a q) (hu.mem q)).1
  have h_mem_725 : ∀ a, constantZero_1 * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => h_loc_5629 a q
  have h_mem_530 : ∀ a, g a ∈ R.W := fun a => by
    have := (residue_factorization_div (h_mem_725 a) hB0).1
    rwa [mul_div_cancel_left₀ _ h_ne_zero_14] at this
  refine ⟨h_mem_530, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.exists_surjective_residue_map_1 (constantZero_1 * g a) =
      ∑ q, R.constant_growth_data (algebraMap F k (w a q)) • R.exists_surjective_residue_map_1 (u q) := fun a => by
    rw [hg a, residue_sum fun q _ => h_loc_5629 a q]
    exact Finset.sum_congr rfl fun q _ => (mul_mem_and_residue_eq_smul (wed_100 a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.constant_growth_data (algebraMap F k (w a q))) • R.exists_surjective_residue_map_1 (u q) = 0 := by
    have h1 : ∑ a, l a • R.exists_surjective_residue_map_1 (constantZero_1 * g a) = R.exists_surjective_residue_map_1 constantZero_1 * ∑ a, l a • R.exists_surjective_residue_map_1 (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [reduction_mul_of_le_one h_mem_1381 (h_mem_530 a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [blo_104] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [constant_growth_map_one] using hc
  · intro a _ hab
    simp [hab, constant_growth_map_zero]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem IntegralDifferentialBasis.rational_eval_of_projective_valuation (h : R.IntegralDifferentialBasis (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := transcendental_of_growth h.dedekind_data_2.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem aeval_eq_sum_fin {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem IntegralDifferentialBasis.exists_unit_common_denominator [Mie_100 k L]
    (h : R.IntegralDifferentialBasis (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.induced_real_valuation (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.exists_homogeneous_chart_system F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.exists_smul_valuation_eq_one F (h.rational_eval_of_projective_valuation hP)
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.rational_eval_of_projective_valuation (mul_ne_zero (C_ne_zero.mpr has_matrix_derivative_at_ratio) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem IntegralDifferentialBasis.exists_residue_independent_basis [Mie_100 k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.IntegralDifferentialBasis (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.ResidueIndependentFamily fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, h_loc_12674, hc⟩ := h.exists_unit_common_denominator (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have is_unit_of_matrix_base_change : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_eq_sum_fin (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun is_unit_of_matrix_base_change f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, blo_104, wed_100⟩ := exists_bounded_echelon_basis (R.induced_real_valuation.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.ResidueIndependentFamily fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.residue_independent_pow_mul_basis.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have h_loc_2977 : R.ResidueIndependentFamily fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine residue_independent_expansion hu h_loc_12674 (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => wed_100 a q)
      (J := J) (fun a b => blo_104 a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert h_loc_2977.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem ResidueFieldGeneration.exists_residue_independent_basis [Mie_100 k L] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] (h : R.ResidueFieldGeneration K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.ResidueIndependentFamily fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.exists_lifted_field_basis
  exact hy.exists_residue_independent_basis E

theorem DegreePreservingParameter.finrank_base_change_eq [Mie_100 k L] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {t : L} (h : R.DegreePreservingParameter t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional analytic_growth_bound_of_local_estimates (R.arithmetic_submodule E) ∧ finrank analytic_growth_bound_of_local_estimates (R.arithmetic_submodule E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.exists_lifted_field_basis
  have hy' : R.IntegralDifferentialBasis (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := IntegralDifferentialBasis.exists_residue_independent_basis (F := k) hy' E
  have lie_bracket_eq_zero_of_ne : R.ResidueIndependentFamily fun a => (e a : L) := by simpa using he
  have hlo_136 : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.arithmetic_submodule E = Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun a => R.exists_surjective_residue_map_1 (e a : L)) :=
    (congrArg R.arithmetic_submodule hlo_136).symm.trans lie_bracket_eq_zero_of_ne.reduction_span_of_residue_independent
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite analytic_growth_bound_of_local_estimates (Set.finite_range _)
  · rw [hres, finrank_span_eq_card lie_bracket_eq_zero_of_ne.linearIndependent, Fintype.card_fin]

theorem DegreePreservingParameter.finrank_le_of_residue_inclusion [Mie_100 k L] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {t : L} (h : R.DegreePreservingParameter t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule analytic_growth_bound_of_local_estimates ArithmeticCompatibility} [FiniteDimensional analytic_growth_bound_of_local_estimates E']
    (hE : ∀ f ∈ E, R.exists_surjective_residue_map_1 f ∈ E') : finrank k E ≤ finrank analytic_growth_bound_of_local_estimates E' := by
  rw [← (h.finrank_base_change_eq E).2]
  exact Submodule.finrank_mono (reduction_le_iff.mpr hE)

theorem DegreePreservingParameter.specialization_finrank_bound [Mie_100 k L] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {t : L} (h : R.DegreePreservingParameter t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule analytic_growth_bound_of_local_estimates ArithmeticCompatibility} [FiniteDimensional analytic_growth_bound_of_local_estimates E']
    (hE : ∀ f ∈ E, R.exists_surjective_residue_map_1 f ∈ E') (hd : finrank analytic_growth_bound_of_local_estimates E' ≤ finrank k E) : R.arithmetic_submodule E = E' :=
  Submodule.eq_of_le_of_finrank_le (reduction_le_iff.mpr hE) ((h.finrank_base_change_eq E).2 ▸ hd)

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
