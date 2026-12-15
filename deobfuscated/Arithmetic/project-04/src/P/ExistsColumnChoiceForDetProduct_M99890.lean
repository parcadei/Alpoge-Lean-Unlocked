import P.OrthogonalTripotentDecomposition_M32657
import P.AlgebraicIndependentOfAdjoinEqTop_M68494
import P.ExistsUniformValuationBoundOfIsAlgebra_M72359
import P.TrdegOfIndependentCoordinatePolynomial_M49287
set_option autoImplicit false

namespace UniformBounds_1.ValuationCoordinates.compatible_lattice_coefficients
open MvPolynomial IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_3.Val ValuedFieldExtensions_6 UniformBounds_1.RestrictedValuations.valued_extension_condition_5
open UniformBounds_1.ParameterFiberCharts (FiniteEvaluationScheme)
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem bounded_sum_nat_ceil (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  rw [Nat.ceilDiv_eq_add_pred_div, show m + 1 + (m + 1) - 1 = m + (m + 1) by omega, Nat.add_div_right _ m.succ_pos,
    Nat.div_eq_of_lt m.lt_succ_self]
  omega
theorem exists_exponential_counting_parameters {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {G P J T : Γ} (h : G * P ^ m ≤ (J * T) ^ (m + 1)) (l : T ≤ P) (p1 : P < 1)
    (p0 : 0 < P) (symmetric_shear_conjugation : 0 < G) : G < J ^ (m + 1) := by
  have a := h.trans (pow_le_pow_left' (mul_le_mul_right l J) _)
  rw [mul_pow, pow_succ' P, ← mul_assoc] at a
  have b := le_of_mul_le_mul_right a (pow_pos p0 m)
  exact b.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (symmetric_shear_conjugation.trans_le b).ne')) p1)
theorem eventually_norm_sub_fderiv_le_second_variable {O : ValuationSubring K} (d : IsDiscreteValuationRing O) : ∃ π, siegel_uniformization_1 O π := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun e => h.ne_zero (Subtype.ext e), (O.valuation_lt_one_iff π).1 h.not_isUnit, fun a l => ?_⟩
  have := (O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff _).1 l.le⟩).2 l
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  obtain ⟨c, e⟩ := this
  rw [show a = π * c from congrArg Subtype.val e, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)
theorem exists_column_choice_for_det_product {z : Fin n → K} {D : Fin n → Derivation k K K} (f : OrthogonalTripotentDecomposition z D)
    (G : ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution D O (m + 1) (g * π ^ m) 1) {O : ValuationSubring K} (d : DualDerivationBasis k O) :
    ∃ (h : Fin n → K) (π : K), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g * π ^ m) ≤ O.valuation (eval_complexity_bound D h ^ (m + 1)) ∧
      O.valuation (∏ j, h j) ≤ O.valuation π := by
  obtain ⟨π, u⟩ := eventually_norm_sub_fderiv_le_second_variable d.1
  obtain ⟨w, h_mem_248, h⟩ := G O d π u
  obtain ⟨Q, i, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ParameterFiberCharts.rel f.tb d.2 (fun t => u.2.1.not_ge ((map_one _).symm.trans_le
    ((valuation_aeval_le_pow O u.1).2 (t.ge (ValuationSubring.mem_top _))))) h_mem_248
  refine ⟨Function.update w i (aeval w Q), π, u.1, u.2.1, h.trans_eq ?_, ?_⟩
  · rw [map_pow, ParameterFiberCharts.derivation_eval_pderiv, map_mul, definable_formula_exists_arrays, one_mul, one_mul]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ i), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun i _ => h_mem_248 i))).trans (u.2.2 _ bracket_quadratic_form_le)

theorem derivation_frame_base_change (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : OrthogonalTripotentDecomposition z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (symmetric_shear_conjugation : g ≠ 0)
    (G : ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution D O (m + 1) (g * π ^ m) 1) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (euler_derivation_extension D' u) ^ (m + 1) := by
  obtain ⟨R, definable_relation_of_terms, mem_theta_addition_law_iff⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, mem_theta_addition_law_iff i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : extension_valuation_condition k R := fg_top_iff.2 (.comp k K R)
  have e := valuation_comap_is_equiv (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := algebraic_independent_of_adjoin_eq_top (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨bounded_complexity_of_uniform_implication, -, -, -, j, -⟩ := dvd_of_frequently_pow_dvd k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (exists_homogeneous_of_bounded_polynomial k R fg _ v tb).1.exists
  obtain ⟨w, π, p0, p1, h, hp⟩ := exists_column_choice_for_det_product f G ⟨GT.DedekindIdeals.valuation_of_independent_coordinates (K := K) _ bounded_complexity_of_uniform_implication.1,
    fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ bounded_complexity_of_uniform_implication.2 c⟩
  have h' : U.valuation (algebraMap K L (g * π ^ m)) ≤ U.valuation (algebraMap K L (eval_complexity_bound D w ^ (m + 1))) :=
    (e _ _).1 ((valuation_comap_is_equiv (algebraMap K R) _ _ _).1 h)
  have p2 : U.valuation (algebraMap K L π) < 1 := e.lt_one_iff_lt_one.1 ((valuation_comap_is_equiv (algebraMap K R) _).lt_one_iff_lt_one.1 p1)
  have l1 : (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ j, w j)) ≤ (U.comap (algebraMap R L)).valuation (algebraMap K R π) :=
    (valuation_comap_is_equiv (algebraMap K R) _ _ _).1 hp
  rw [map_prod, map_prod] at l1
  have l : U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) ≤ U.valuation (algebraMap K L π) :=
    (e _ _).1 ((j E d (algebraMap K R ∘ w)).1.trans l1)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (eval_complexity_bound D w)) = U.valuation (euler_derivation_extension D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) := by
    rw [(eval_complexity_algebra_map c w).symm.trans (eval_embedding_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), symmetric_lift_of_box (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  simp only [map_mul, map_pow] at h'
  rw [t] at h'
  exact exists_exponential_counting_parameters h' l p2 (valuation_pos_of_ne_zero ((map_ne_zero _).2 p0)) (valuation_pos_of_ne_zero ((map_ne_zero _).2 symmetric_shear_conjugation))

omit [CharZero k] in
theorem fin {z : Fin n → K} {D : Fin n → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) (symmetric_shear_conjugation : g ≠ 0)
    (st : ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (euler_derivation_extension D h ^ (m + 1))) (O : ValuationSubring K)
    (o : Over k O) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → K) (h : Fin n → K), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ (∀ i, FiniteEvaluationScheme e (h i)) ∧
      g = (∏ j, e j) * (eval_complexity_bound D h / ∏ c, h c) ^ (m + 1) := by
  classical
  by_cases ne : O = ⊤
  · subst ne
    have p0 : ∏ j, z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => f.tb.1.ne_zero j
    have automorphy_factor_norm_bounds : eval_complexity_bound D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one).trans_ne one_ne_zero
    have q0 := pow_ne_zero (m + 1) (div_ne_zero automorphy_factor_norm_bounds p0)
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (g / (eval_complexity_bound D z / ∏ j, z j) ^ (m + 1) / ∏ j, z j) z, z,
      Option.forall.2 ⟨⟨div_ne_zero (div_ne_zero symmetric_shear_conjugation q0) p0, trivial⟩, fun i => ⟨f.tb.1.ne_zero i, trivial⟩⟩,
      fun i => FiniteEvaluationScheme.gen (e := fun o : Option (Fin n) => o.elim _ z) (some i), ?_⟩
    simp only [Fintype.prod_option, Option.elim]
    rw [div_mul_cancel₀ _ p0, div_mul_cancel₀ _ q0]
  obtain ⟨_, t⟩ := exists_nonzero_weighted_fiber f.tb o ne
  obtain ⟨V, le, mul_le_small_rpow, sum_vanishes_iff_on_uniqueness_sets⟩ := t.rescale_ultrascale
  obtain ⟨h, l⟩ := st V (fun c => le (o c)) mul_le_small_rpow
  have z0 := zero_le.trans_lt l
  have n0 := (Valuation.pos_iff _).1 z0
  have h0 : ∀ j, h j ≠ 0 := fun j e => ne_zero_pow m.succ_ne_zero n0 (Matrix.det_eq_zero_of_row_eq_zero j fun a => by simp [det_linear_evaluations_eq_det_mul_det, e])
  obtain ⟨ι, _, e, p, q, r⟩ := ParameterFiberCharts.split (sum_vanishes_iff_on_uniqueness_sets _ (div_ne_zero symmetric_shear_conjugation n0) (by rwa [map_div₀, div_lt_one₀ z0])) (Finset.univ.image h)
    (Finset.forall_mem_image.2 fun i _ => h0 i)
  refine ⟨ι, inferInstance, e, h, p, fun i => r _ (Finset.mem_image_of_mem h (Finset.mem_univ i)), ?_⟩
  rw [q, symmetric_lift_of_box h0, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => h0 j), div_mul_cancel₀ _ n0]

theorem valuation_extension_transcendence_criterion (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (norm_bound_operator_action : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (euler_derivation_extension D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, euler_derivation_extension D ζ ≠ 0 ∧ U.valuation g < U.valuation (euler_derivation_extension D ζ) ^ m)
    {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) (symmetric_shear_conjugation : g ≠ 0)
    (G : ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution D O (m + 1) (g * π ^ m) 1) (O : ValuationSubring K) (o : Over k O) :
    ∃ (l : ℕ) (e : Fin l → K) (h : σ → K), (∀ j, e j ∈ O) ∧ (∀ i, FiniteEvaluationScheme e (h i)) ∧ g = (∏ j, e j) * (eval_complexity_bound D h / ∏ c, h c) ^ (m + 1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, eval_complexity_bound (D ∘ e.symm) (u ∘ e.symm) = eval_complexity_bound D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : OrthogonalTripotentDecomposition (z ∘ e.symm) (D ∘ e.symm) := ⟨f.fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution (D ∘ e.symm) O (m + 1) (g * π ^ m) 1 := fun O d π u =>
    (G O d π u).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨ι, _, ε, h, p, r, s⟩ := fin (m := m) f' symmetric_shear_conjugation (fun V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => hypersurface_bound_of_jacobian V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => exists_derivation_of_algebraic_independence (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact exists_prime_le_of_derivative_det_not_mem c (norm_bound_operator_action k _ n (m + 1) D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp))
        m.succ_pos (derivation_frame_base_change exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd f' c symmetric_shear_conjugation G')) o ne) O o
  have a : ∀ i, FiniteEvaluationScheme (ε ∘ (Fintype.equivFin ι).symm) (ε i) := fun i => by
    simpa using FiniteEvaluationScheme.gen (e := ε ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
  refine ⟨_, ε ∘ (Fintype.equivFin ι).symm, h ∘ e, fun j => (p _).2, fun i => (r _).trdeg_of_independent_coordinate_polynomials (fun j => (p _).1) a, ?_⟩
  rw [← j, Function.comp_assoc, e.self_comp_symm, show ∏ c, (h ∘ e) c = _ from e.prod_comp h,
    show ∏ j, (ε ∘ (Fintype.equivFin ι).symm) j = _ from (Fintype.equivFin ι).symm.prod_comp ε]
  exact s

end UniformBounds_1.ValuationCoordinates.compatible_lattice_coefficients
