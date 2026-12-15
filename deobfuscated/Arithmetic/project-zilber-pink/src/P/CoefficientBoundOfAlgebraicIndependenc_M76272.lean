import P.HolomorphicBoundOfPolynomialMul_M98786
import P.PadicComplexValuation_M47903
import P.UniformBoundOfProjectiveGenerators_M13017

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.V
open MvPolynomial W W.IntegralPolynomials_2 A K Pointwise
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)

variable {κ τ σ Λ : Type} {e : ℕ}
abbrev CompatibleTorsionAction (ω : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (polynomial_relation_ideal Alg_100 ω)
theorem mem_residue_set_of_plane_le (ω : κ → ℂ) : ω ∈ CompatibleTorsionAction ω := by
  exact mem_zero_locus_iff_aeval.2 fun _ h => h
theorem vanishing_dichotomy [Fintype κ] {ω : κ → ℂ} {P P' : MvPolynomial κ ℂ} (h : ∀ v ∈ CompatibleTorsionAction ω, eval v P * eval v P' = 0) :
    (∀ v ∈ CompatibleTorsionAction ω, eval v P = 0) ∨ ∀ v ∈ CompatibleTorsionAction ω, eval v P' = 0 := by
  exact ((pol_102 ω).mem_or_mem (exists_computable_phase_bound.2 fun v wed_100 => (map_mul _ _ _).trans (h v wed_100))).imp exists_computable_phase_bound.1 exists_computable_phase_bound.1
theorem minimal_relation_of_independent_eval [Fintype κ] (ω : κ → ℂ) (wt : σ → ℕ) (p : σ → MvPolynomial κ ℂ) : root_algebra_compatibility (CompatibleTorsionAction ω) wt fun v o => eval v (p o) := by
  intro j j' P P' _ _ h
  simp only [← ev_aeval, map_mul] at h ⊢
  exact vanishing_dichotomy h
theorem eq_zero_of_torsion_vanishing_2 [Fintype κ] [Fintype τ] {ω : κ → ℂ} {j : τ → κ} (h : AlgebraicIndependent Alg_100 (ω ∘ j)) (F : MvPolynomial τ ℂ)
    (h0 : ∀ v ∈ CompatibleTorsionAction ω, eval (v ∘ j) F = 0) : F = 0 := by
  by_contra hn
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero hn
  obtain ⟨R, -, r1, r2⟩ := desc' (exists_computable_phase_bound.2 fun v wed_100 => (eval_rename _ _ _).trans (h0 v wed_100)) μ hμ h.injective.of_comp
  rw [algebraicIndependent_iff.1 h R r2] at r1
  exact zero_ne_one r1
theorem finite_evaluation_comparison [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, ArithmeticProjectorData Q x (ω o)) (J : ℕ) : Module.Finite Alg_100 (PolynomialDifferentiation_2.V ω ^ J : PolynomialDifferentiation_2.IteratedIdealBounds) ∧
    Module.finrank Alg_100 (PolynomialDifferentiation_2.V ω ^ J : PolynomialDifferentiation_2.IteratedIdealBounds) ≤ (Q * Fintype.card κ * J + 1) ^ e * Q ^ Fintype.card κ := by
  classical
  obtain ⟨l, s, a0, a1, a2, a3, le_one_sub_inv_mul⟩ := PolynomialDifferentiation_2.homogeneous_mem_span_of_degree_gt ω (fun i => (PolynomialDifferentiation_2.theta_eq_iff_mem_orbit x Q _).1 (h i)) Finset.univ
  rw [Finset.card_univ, ← pow_mul] at a1 le_one_sub_inv_mul
  have h1 : PolynomialDifferentiation_2.map_aeval_eq_zero_of_ker_le l * PolynomialDifferentiation_2.V ω * Submodule.span Alg_100 (s : Set ℂ) ≤ PolynomialDifferentiation_2.V x ^ (Q * Fintype.card κ) * Submodule.span Alg_100 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, PolynomialDifferentiation_2.map_aeval_eq_zero_of_ker_le, PolynomialDifferentiation_2.V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine PolynomialDifferentiation_2.chart_bound_le_of_column_choice.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (PolynomialDifferentiation_2.chart_bound_le_of_column_choice.2 (by simpa using a1)) le_rfl
    · exact le_one_sub_inv_mul i (Finset.mem_univ _)
  have h2 := PolynomialDifferentiation_2.iterated_finite_family_bound h1 J
  rw [← pow_mul, mul_pow, ← PolynomialDifferentiation_2.pow_le_span_theta_addition] at h2
  generalize Q * Fintype.card κ * J = N at h2
  let m : Finset ℂ := (Fintype.piFinset fun _ : Fin e => Finset.range (N + 1)).image fun ν => ∏ i, x i ^ ν i
  have h3 : PolynomialDifferentiation_2.V x ^ N ≤ Submodule.span Alg_100 (m : Set ℂ) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := PolynomialDifferentiation_2.weight_parity_of_finite_steps x N c hc
    rw [aeval_def, eval₂_eq']
    exact Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (p.coeff μ) (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree _ _).trans hp)))))))
  have h4 : ∀ c ∈ PolynomialDifferentiation_2.V ω ^ J, LinearMap.mulLeft Alg_100 (l ^ J) c ∈ Submodule.span Alg_100 ((m * s : Finset ℂ) : Set ℂ) := fun c hc => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span]
    refine h2.trans (mul_le_mul' h3 le_rfl) ?_
    simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul (PolynomialDifferentiation_2.chart_bound_le_of_column_choice.1 le_rfl) hc) (Submodule.subset_span (Finset.mem_coe.2 a3))
  have inj : Function.Injective ((LinearMap.mulLeft Alg_100 (l ^ J)).restrict h4) := fun a b h =>
    Subtype.ext (mul_left_cancel₀ (pow_ne_zero J a0) (congrArg Subtype.val h))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ((finrank_span_finset_le_card _).trans
    (Finset.card_mul_le.trans (Nat.mul_le_mul (Finset.card_image_le.trans (by simp)) a2)))⟩
theorem total_degree_aeval_weighted_le {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ} {Q j : ℕ} (h : ∀ o, (p o).totalDegree ≤ Q * wt o) {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous wt P j) : (aeval p P).totalDegree ≤ Q * j := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun μ hμ => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, ← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h o)).trans (le_of_eq (mul_left_comm _ _ _))))
theorem coefficient_bound_of_algebraic_independence [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, ArithmeticProjectorData Q x (ω o)) {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ}
    (hp : ∀ o, (p o).totalDegree ≤ Q * wt o) :
    PolynomialGrowthFiltration (CompatibleTorsionAction ω) wt (fun v o => eval v (p o)) e (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e) := by
  intro j n P hP li
  obtain ⟨_, h1⟩ := finite_evaluation_comparison x ω h (Q * j)
  let b := Module.finBasis Alg_100 (PolynomialDifferentiation_2.V ω ^ (Q * j) : PolynomialDifferentiation_2.IteratedIdealBounds)
  choose R _ hR using fun i => PolynomialDifferentiation_2.weight_parity_of_finite_steps ω _ _ (b i).2
  have := Module.Finite.span_of_finite ℂ (Set.finite_range fun i (v : CompatibleTorsionAction ω) => aeval v.1 (R i))
  have h2 : n ≤ Module.finrank Alg_100 (PolynomialDifferentiation_2.V ω ^ (Q * j) : PolynomialDifferentiation_2.IteratedIdealBounds) := by
    refine ((finrank_span_eq_card li).trans (Fintype.card_fin n)).ge.trans ((Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      ((finrank_range_le_card fun i (v : CompatibleTorsionAction ω) => aeval v.1 (R i)).trans (Fintype.card_fin _).le))
    rintro _ ⟨i, rfl⟩
    have e : (fun v : CompatibleTorsionAction ω => eval (fun o => eval v.1 (p o)) (P i)) = ∑ μ ∈ (aeval p (P i)).support,
        (aeval p (P i)).coeff μ • fun v : CompatibleTorsionAction ω => ∏ o ∈ μ.support, v.1 o ^ μ o := funext fun v => by
      rw [← ev_aeval, eval_eq, Finset.sum_apply]; rfl
    refine Set.mem_of_eq_of_mem e (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_)
    have h3 := PolynomialDifferentiation_2.exists_uniform_valuation_bound_of_is_algebraic (PolynomialDifferentiation_2.exists_unit_scalar_local_factorization ω) ((le_totalDegree hμ).trans (total_degree_aeval_weighted_le hp (hP i)))
      (PolynomialDifferentiation_2.prod_mem_both_filtrations _ _ _ μ fun o _ => Submodule.pow_mem_pow _ (PolynomialDifferentiation_2.coordinate_mem_span ω o) _)
    have h4 := congrArg Subtype.val (b.sum_repr ⟨_, h3⟩)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => b.repr ⟨_, h3⟩ i, funext fun v => ?_⟩
    have h5 := mem_zero_locus_iff_aeval.1 v.2 (∑ i, b.repr ⟨_, h3⟩ i • R i - ∏ o ∈ μ.support, X o ^ μ o) (by
      simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, hR, sub_eq_zero]
      exact (Submodule.coe_sum _ _ _).symm.trans h4)
    simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, sub_eq_zero] at h5
    exact (Finset.sum_apply _ _ _).trans h5
  refine h2.trans (h1.trans ?_)
  rw [mul_comm, mul_assoc (Q ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [← mul_assoc]; nlinarith [Nat.zero_le (Q * Fintype.card κ * Q)]) _)
theorem homogeneous_coeff_of_weighted_homogeneous [Fintype τ] {k J : ℕ} {F : MvPolynomial (Option τ) ℂ} (h : IsWeightedHomogeneous (exists_nonarchimedean_approximation k) F J) (m : ℕ) :
    ((optionEquivLeft ℂ τ F).coeff m).IsHomogeneous (J - m * k) := by
  intro μ hμ
  rw [optionEquivLeft_coeff_coeff] at hμ
  have := h hμ
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    Option.elim, smul_eq_mul, mul_one, Pi.one_apply] at this ⊢
  omega
theorem exists_specialization_of_independent [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (hi : AlgebraicIndependent Alg_100 (ω ∘ j))
    (hz : ∀ o, ∃ P : Polynomial (MvPolynomial (Fin e) ℂ), P.Monic ∧ ∀ v ∈ CompatibleTorsionAction ω, P.eval₂ (eval (v ∘ j)) (v o) = 0) (x : Fin e → ℂ) :
    ∃ v ∈ CompatibleTorsionAction ω, v ∘ j = x := by
  let π := Ideal.Quotient.mkₐ ℂ (polynomial_relation_ideal Alg_100 ω)
  obtain ⟨χ, hχ⟩ := lo (π.comp (rename j)).toRingHom (fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C r => exact rename_C j r ▸ RingHom.isIntegralElem_map _
    | add a b ha hb => rw [map_add]; exact ha.add _ hb
    | mul_X a o ha =>
      obtain ⟨P, p1, p2⟩ := hz o
      rw [map_mul]
      refine ha.mul _ ⟨P, p1, (Polynomial.hom_eval₂ P (rename j).toRingHom π.toRingHom (X o)).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (exists_computable_phase_bound.2 fun v wed_100 => ?_))⟩
      rw [Polynomial.hom_eval₂, eval_X]
      refine Eq.trans ?_ (p2 v wed_100)
      exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun q => eval_rename _ _ q)) (eval x) fun F hF => by
    rw [eq_zero_of_torsion_vanishing_2 hi F fun v wed_100 => (eval_rename _ _ _).symm.trans (exists_computable_phase_bound.1 (Ideal.Quotient.eq_zero_iff_mem.1 hF) v wed_100), map_zero]
  have e : ∀ P, eval (fun o => χ (π (X o))) P = χ (π P) := fun P => DFunLike.congr_fun (ringHom_ext
    (g := χ.comp π.toRingHom) (fun r => by simpa using (hχ (C r)).symm) fun o => eval_X _) P
  exact ⟨fun o => χ (π (X o)), fun P hP => (e P).trans (by rw [show π P = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]),
    funext fun i => by simpa using hχ (X i)⟩
theorem torsion_vanishing_of_degree_bound [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (ho : ∀ x, ∃ v ∈ CompatibleTorsionAction ω, v ∘ j = x) {Q : ℕ} (entry_condition : 0 < Q)
    (h : ∀ o, ArithmeticProjectorData Q (ω ∘ j) (ω o)) {f : MvPolynomial κ ℂ} {k : ℕ} (hf : f.totalDegree ≤ Q * k)
    (h0 : ∀ v ∈ CompatibleTorsionAction ω, ∀ n : Fin e → ℕ, (∀ i, n i ≤ (e + 1) * (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e * (e + 1) ^ e * k)) →
      (v ∘ j = fun i => (n i : ℂ)) → eval v f = 0) : ∀ v ∈ CompatibleTorsionAction ω, eval v f = 0 := by
  classical
  let p : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim f (Fin.cons 1 fun i => X (j i))
  obtain ⟨F, pair_eq_code_of_equality, f1, -, f2⟩ := count_1 (coefficient_bound_of_algebraic_independence _ ω h (wt := exists_nonarchimedean_approximation k) (p := p) fun o => by
    rcases o with _ | i
    · exact hf
    · cases i using Fin.cases <;> simp [p, Nat.succ_le_of_lt entry_condition]) k X fun o => isWeightedHomogeneous_X ℂ _ o
  rw [aeval_X_left_apply, ← eval_germ_of_proportional_coordinates, weighted_matrix_eq_zero_iff f1] at f2
  obtain ⟨m, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ (m : ℕ) (q : _), optionEquivLeft ℂ _ F = (Polynomial.X - Polynomial.C 0) ^ m * q ∧
      ¬Polynomial.X - Polynomial.C 0 ∣ q := ⟨_, Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 pair_eq_code_of_equality) 0⟩
  rw [map_zero, sub_zero] at bracket_quadratic_form_le definable_formula_exists_arrays
  have h1 := homogeneous_coeff_of_weighted_homogeneous f1 m
  rw [bracket_quadratic_form_le, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
  obtain ⟨G, rfl⟩ := (optionEquivLeft ℂ _).surjective q
  rw [← optionEquivLeft_X_none, ← map_pow, ← map_mul, (optionEquivLeft ℂ _).injective.eq_iff] at bracket_quadratic_form_le
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero (mt Polynomial.X_dvd_iff.2 definable_formula_exists_arrays)
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := eq_zero_of_grid_vanishing (DifferentialMeasure_1.dehomogenize_ne_zero_of_is_homogeneous ((optionEquivLeft ℂ _ G).coeff 0)) fun e => hμ (by
    rw [← DifferentialMeasure_1.coeff_dehomogenize_of_mem_support h1 (mem_support_iff.2 hμ), e]; rfl)
  obtain ⟨v, v1, v2⟩ := ho fun i => n i
  rcases vanishing_dichotomy (ω := ω) (P := f ^ m) (P' := aeval p G) fun v wed_100 => by
      have := f2 v wed_100
      rw [bracket_quadratic_form_le, map_mul, map_pow, eval_X] at this
      rw [ev_aeval, map_pow]
      exact this with h2 | h2
  · exact fun v wed_100 => eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans (h2 v wed_100))
  · refine absurd ((DifferentialMeasure_1.eval_dehomogenize_2 (RingHom.id ℂ) _ _).trans ((eval_option_coeff_zero G _).trans (Eq.trans ?_ ((ev_aeval _ _ _).symm.trans (h2 v v1))))) power_growth_estimate_of_le_pow
    refine congrArg (fun x => eval x G) (funext fun o => ?_)
    rcases o with _ | i
    · exact (h0 v v1 n (fun i => (n1 i).trans ((DifferentialMeasure_1.total_degree_dehomogenize_le h1).trans (Nat.sub_le _ _))) v2).symm
    · cases i using Fin.cases <;> simp [p, ← v2]

theorem theta_bound_apply {A : Type} [Fintype κ] {Y : Set A} {B : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : BoundedArithmeticTheta Y B k a b) {y : A} (hy : y ∈ Y) :
    Le B k (a y) (b y) := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h
  refine ⟨fun O ρ hρ => ?_, fun φ => transpose_mul_form_eq_form_mul φ _ _ ?_⟩
  · have nonpos_of_binary_coordinates : ∀ c : ℂ, IsIntegral ℤ c → c ∈ O := fun c hc => by
      obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 hc.tower_top
      exact x.2
    obtain ⟨q, bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap O ℂ)
      (P.map (eval fun i => ρ * b y i))).2 fun m => ⟨⟨eval (fun i => ρ * b y i) (P.coeff m), by
        rw [eval_eq]
        exact sum_mem fun μ _ => mul_mem (nonpos_of_binary_coordinates _ ((p2 m).2 μ)) (prod_mem fun i _ => pow_mem (hρ i) _)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩) (p1.map _)
    obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ) (x := ρ ^ k * a y)).1 ⟨q, definable_formula_exists_arrays, by
      rw [← Polynomial.eval_map, bracket_quadratic_form_le, Polynomial.eval_map]
      exact (ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun m => (p2 m).1) ρ (a y) (b y)).trans (mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero y hy))⟩
    exact hx ▸ x.2
  · refine Eq.trans ?_ ((Polynomial.hom_eval₂ _ _ φ.toRingHom _).symm.trans ((congrArg _ (projection_eq_of_bracket_eq_zero y hy)).trans (map_zero _)))
    exact congrArg (fun f => P.eval₂ f _) (comp_eval₂Hom (RingHom.id ℂ) (b y) φ.toRingHom).symm
theorem adjoint_smul_condition [Fintype τ] {k : ℕ} {H : MvPolynomial (Option τ) ℂ} (m : (optionEquivLeft ℂ τ H).Monic) {n : ℕ}
    (hn : (optionEquivLeft ℂ τ H).natDegree = n) (n0 : 0 < n) : MonomialPhaseOperator k n (weightedHomogeneousComponent (exists_nonarchimedean_approximation k) (n * k) H) := by
  classical
  have h1 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (exists_nonarchimedean_approximation k) (n * k) H)).natDegree ≤ n := by
    rw [natDegree_optionEquivLeft] at hn ⊢
    exact degreeOf_le_iff.2 fun μ hμ => degreeOf_le_iff.1 hn.le μ
      (Finset.mem_filter.1 (support_weightedHomogeneousComponent (w := exists_nonarchimedean_approximation k) (n * k) H ▸ hμ)).1
  have h2 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (exists_nonarchimedean_approximation k) (n * k) H)).coeff n = 1 := by
    ext μ
    rw [optionEquivLeft_coeff_coeff, coeff_weightedHomogeneousComponent, ← optionEquivLeft_coeff_coeff,
      show (optionEquivLeft ℂ τ H).coeff n = 1 from hn ▸ m.coeff_natDegree, coeff_one]
    by_cases h : 0 = μ
    · subst h; simp [Finsupp.weight_eq_sum, Fintype.sum_option]
    · simp [h]
  exact ⟨n0, weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 (h2.trans_ne one_ne_zero), Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h1 h2⟩
theorem finite_type_subalgebra_generators {𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] [Algebra.FiniteType ℂ 𝔄] [Fintype τ] [Fintype Λ] (s γ : τ → 𝔄)
    (hγ : AlgebraicIndependent ℂ γ) (b : Λ → 𝔄) (hb : ∀ T : Subalgebra ℂ 𝔄, SubspaceDivisorData T → (∀ j, s j ∈ T) → ∀ i, b i ∈ T)
    (hs : ∀ T : Subalgebra ℂ 𝔄, SubspaceDivisorData T → (∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) → (∀ i, b i ∈ T) → ∀ x, x ∈ T) (a p h : 𝔄) (p0 : p ≠ 0)
    (H : ∀ N₀, ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : 𝔄 →ₐ[ℂ] ℂ, χ p ≠ 0 → (∀ i, ‖χ (b i)‖ ≤ R) → ‖χ a‖ ^ N * ‖χ p‖ ≤ K * ‖χ h‖) :
    AlgebraicIndependent ℂ s ∧ ∃ H : MvPolynomial (Option τ) ℂ, (optionEquivLeft ℂ τ H).Monic ∧
      0 < (optionEquivLeft ℂ τ H).natDegree ∧ aeval (fun o : Option τ => o.elim a s) H = 0 := by
  have al : ∀ (P : Type) [CommRing P] [IsDomain P] [Algebra ℂ P] [Algebra P 𝔄] [IsScalarTower ℂ P 𝔄],
      (∀ j, ∃ p, algebraMap P 𝔄 p = s j) → Algebra.IsAlgebraic P 𝔄 := fun P _ _ _ _ _ h => by
    have c : SubspaceDivisorData ((Subalgebra.algebraicClosure P 𝔄).restrictScalars ℂ) := fun x hx => by
      have hx' : IsIntegral (Subalgebra.algebraicClosure P 𝔄) x := hx
      exact hx'.trans_isAlgebraic P
    exact ⟨hs _ c (fun x y hy frame_residual hx => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero frame_residual) hy hx) (hb _ c fun j => by
      obtain ⟨p, hp⟩ := h j
      exact hp ▸ isAlgebraic_algebraMap p)⟩
  have := al (Algebra.adjoin ℂ (Set.range s)) fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩
  have ind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have := al (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X s j⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) 𝔄
  have hα := algebraic_extension_polynomial_relation (τ := τ) a p h p0 b (hb ((integralClosure (MvPolynomial τ ℂ) 𝔄).restrictScalars ℂ)
    (fun y hy => isIntegral_trans (R := MvPolynomial τ ℂ) (A := integralClosure (MvPolynomial τ ℂ) 𝔄) y hy)
    fun j => aeval_X (R := ℂ) s j ▸ isIntegral_algebraMap (x := X j)) fun N₀ => by
      obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := H N₀
      refine ⟨N, n1, fun R => (power_growth_estimate_of_le_pow R).imp fun K hK => ⟨hK.1, fun χ hχ => hK.2 ⟨χ, fun r => ?_⟩⟩⟩
      exact (congrArg χ (aeval_C s r).symm).trans (hχ r)
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) a)
  exact ⟨ind, H, hH ▸ minpoly.monic hα, hH ▸ minpoly.natDegree_pos hα, by rw [← opt, hH]; exact minpoly.aeval _ a⟩

end finite_scale_index.polynomial_differential_condition_15.V
