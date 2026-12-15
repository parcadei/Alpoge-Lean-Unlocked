import P.OrthogonalTripotentDecomposition_M32657
import P.AlgebraicIndependentOfAdjoinEqTop_M68494
import P.ExistsUniformValuationBoundOfIsAlgebra_M72359
set_option autoImplicit false

namespace UniformBounds_1.RestrictedValuations.valued_extension_condition_5
open MvPolynomial IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_3.Val ValuedFieldExtensions_6
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem derivation_frame_base_change (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : OrthogonalTripotentDecomposition z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (symmetric_shear_conjugation : g ≠ 0)
    (G : PairedRepresentationBounds D m (fun _ => 1) g) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0) (p : U.valuation (u 0) < 1)
    (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) : U.valuation (algebraMap K L g) < U.valuation (euler_derivation_extension D' u) ^ m := by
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
  obtain ⟨w, h_mem_248, h⟩ := G _ ⟨GT.DedekindIdeals.valuation_of_independent_coordinates (K := K) _ bounded_complexity_of_uniform_implication.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ bounded_complexity_of_uniform_implication.2 c⟩
  rw [one_mul, ← map_pow] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (eval_complexity_bound D w ^ m)) := (e _ _).1 ((valuation_comap_is_equiv (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_248)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (eval_complexity_bound D w)) = U.valuation (euler_derivation_extension D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) := by
    rw [(eval_complexity_algebra_map c w).symm.trans (eval_embedding_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), symmetric_lift_of_box (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_pow, map_pow, t] at h'
  exact h'.trans_lt (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    ((valuation_pos_of_ne_zero ((map_ne_zero _).2 symmetric_shear_conjugation)).trans_le h').ne'))) l) zero_le m0.ne')

theorem fin (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (finite_bound_of_analytic_condition : etale_solution_closure_laws) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) (m0 : 0 < m) (G : PairedRepresentationBounds D m (fun _ => 1) g)
    (st : g ≠ 0 → ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (euler_derivation_extension D h ^ m)) (O : ValuationSubring K) (o : Over k O) : EtaleSolution D O m g 1 := by
  by_cases symmetric_shear_conjugation : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [symmetric_shear_conjugation]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show eval_complexity_bound D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := exists_nonzero_weighted_fiber f.tb o ne
  obtain ⟨V, le, mul_le_small_rpow, sum_vanishes_iff_on_uniqueness_sets⟩ := t.rescale_ultrascale
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * euler_derivation_extension D h) ^ m from h.elim fun a h => h.elim fun h l => exists_integral_tuple_of_valuation_bound sum_vanishes_iff_on_uniqueness_sets m0 symmetric_shear_conjugation l.1 l.2
  by_cases c : ∃ π, siegel_uniformization_1 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have bounded_complexity_of_uniform_implication : DualDerivationBasis k V := ⟨valuation_of_independent_coordinates V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((sum_vanishes_iff_on_uniqueness_sets π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        exists_uniform_valuation_bound_of_is_algebraic V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((valuation_aeval_le_pow V fun e => x0 (Subtype.ext e)).2 (le ((valuation_aeval_le_pow O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, exists_monic_division_degree_bound, un⟩ := dvd_of_locally_bounded_ratio k K f.fg _ z D f V bounded_complexity_of_uniform_implication
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, quotient_valuation_subring, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (valuation_pos_of_ne_zero p0)] at h
      rw [symmetric_lift_of_box (bound_succ_of_transfer ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => quotient_valuation_subring i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((finite_bound_of_analytic_condition k K f.fg _ z D f V bounded_complexity_of_uniform_implication).2.1 u i m g 1 exists_monic_division_degree_bound un).1 (G V bounded_complexity_of_uniform_implication)
      rw [one_mul, symmetric_lift_of_box exists_monic_division_degree_bound.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le exists_monic_division_degree_bound.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (dvd_of_frequently_pow_dvd k K f.fg _ V u i exists_monic_division_degree_bound).2.1 j))
  · obtain ⟨h, l⟩ := st symmetric_shear_conjugation V o' mul_le_small_rpow
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := exists_linear_map_of_period_uniformization V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero symmetric_shear_conjugation ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem derivation_valuation_estimate_1 (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (norm_bound_operator_action : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (euler_derivation_extension D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, euler_derivation_extension D ζ ≠ 0 ∧ U.valuation g < U.valuation (euler_derivation_extension D ζ) ^ m) : valuation_extension_hypothesis_7 := by
  intro k K _ _ _ _ fg σ _ _ z D f m m0 g G O o
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, eval_complexity_bound (D ∘ e.symm) (u ∘ e.symm) = eval_complexity_bound D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : OrthogonalTripotentDecomposition (z ∘ e.symm) (D ∘ e.symm) := ⟨fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : PairedRepresentationBounds (D ∘ e.symm) m (fun _ => 1) g := fun O d => (G O d).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨u, a, b⟩ := fin dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition f' m0 G' (fun symmetric_shear_conjugation V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => hypersurface_bound_of_jacobian V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => exists_derivation_of_algebraic_independence (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact exists_prime_le_of_derivative_det_not_mem c (norm_bound_operator_action k _ n m D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp)) m0
        (derivation_frame_base_change exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd f' c m0 symmetric_shear_conjugation G')) o ne) O o
  exact ⟨u ∘ e, fun _ => a _, by rwa [← j, Function.comp_assoc, e.self_comp_symm]⟩

end UniformBounds_1.RestrictedValuations.valued_extension_condition_5
