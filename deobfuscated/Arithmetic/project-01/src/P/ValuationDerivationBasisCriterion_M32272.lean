import P.SquareCornerBounds_M87876
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.DerivationFrameBaseChange_M15410
import P.ValuationSmallCoordinateEstimate_M70858
import P.ExistsColumnChoiceForDetProduct_M76586
set_option autoImplicit false

namespace root_coordinate_subspace.ValuationRestriction_16
open MvPolynomial IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_3.Val ValuedFieldExtensions_6 UniformBounds_1 UniformBounds_1.RestrictedValuations
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem derivation_decomposition_transport (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (symmetric_shear_conjugation : g ≠ 0)
    {ι : Type} [Fintype ι] {τ : ι → K} (G : ∀ O, DualDerivationBasis k O → ∃ i, EtaleSolution D O m g (O.valuation (τ i))) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (euler_derivation_extension D' u) ^ m * sup_coordinate_valuation U (algebraMap K L ∘ τ) := by
  obtain ⟨R, definable_relation_of_terms, mem_theta_addition_law_iff⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, mem_theta_addition_law_iff i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : extension_valuation_condition k R := fg_top_iff.2 (.comp k K R)
  have e := valued_extension_condition_5.valuation_comap_is_equiv (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := valued_extension_condition_5.algebraic_independent_of_adjoin_eq_top (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨bounded_complexity_of_uniform_implication, -, -, -, j, -⟩ := dvd_of_frequently_pow_dvd k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (exists_homogeneous_of_bounded_polynomial k R fg _ v tb).1.exists
  obtain ⟨i, w, h_mem_248, h⟩ := G _ ⟨GT.DedekindIdeals.valuation_of_independent_coordinates (K := K) _ bounded_complexity_of_uniform_implication.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ bounded_complexity_of_uniform_implication.2 c⟩
  rw [← map_pow, ← map_mul] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (τ i * eval_complexity_bound D w ^ m)) := (e _ _).1 ((valued_extension_condition_5.valuation_comap_is_equiv (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_248)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (eval_complexity_bound D w)) = U.valuation (euler_derivation_extension D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)) := by
    rw [(eval_complexity_algebra_map c w).symm.trans (eval_embedding_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), valued_extension_condition_5.symmetric_lift_of_box (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_mul, map_mul, map_pow, map_pow, t] at h'
  have z0 := ((valuation_pos_of_ne_zero ((map_ne_zero _).2 symmetric_shear_conjugation)).trans_le h').ne'
  exact h'.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    (right_ne_zero_of_mul z0)))) l) zero_le m0.ne') (zero_lt_iff.2 (left_ne_zero_of_mul z0))).trans_le
      ((mul_comm _ _).trans_le (mul_le_mul' le_rfl (UniformBounds_1.valuation_le_sup_1 U (algebraMap K L ∘ τ) i))))

theorem valuation_derivation_basis_criterion (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (finite_bound_of_analytic_condition : etale_solution_closure_laws) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) (m0 : 0 < m) (O : ValuationSubring K) (o : Over k O)
    (G : ∀ V, O ≤ V → DualDerivationBasis k V → EtaleSolution D V m g 1) (st : g ≠ 0 → ∀ V, O ≤ V → V ≠ ⊤ → ∃ h, V.valuation g < V.valuation (euler_derivation_extension D h ^ m)) : EtaleSolution D O m g 1 := by
  by_cases symmetric_shear_conjugation : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [symmetric_shear_conjugation]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show eval_complexity_bound D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := exists_nonzero_weighted_fiber f.tb o ne
  obtain ⟨V, le, mul_le_small_rpow, sum_vanishes_iff_on_uniqueness_sets⟩ := t.rescale_ultrascale
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * euler_derivation_extension D h) ^ m from h.elim fun a h => h.elim fun h l => valued_extension_condition_5.exists_integral_tuple_of_valuation_bound sum_vanishes_iff_on_uniqueness_sets m0 symmetric_shear_conjugation l.1 l.2
  by_cases c : ∃ π, siegel_uniformization_1 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have bounded_complexity_of_uniform_implication : DualDerivationBasis k V := ⟨valued_extension_condition_5.valuation_of_independent_coordinates V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((sum_vanishes_iff_on_uniqueness_sets π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        valued_extension_condition_5.exists_uniform_valuation_bound_of_is_algebraic V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((valuation_aeval_le_pow V fun e => x0 (Subtype.ext e)).2 (le ((valuation_aeval_le_pow O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, exists_monic_division_degree_bound, un⟩ := dvd_of_locally_bounded_ratio k K f.fg _ z D f V bounded_complexity_of_uniform_implication
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, quotient_valuation_subring, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (valuation_pos_of_ne_zero p0)] at h
      rw [valued_extension_condition_5.symmetric_lift_of_box (valued_extension_condition_5.bound_succ_of_transfer ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => quotient_valuation_subring i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((finite_bound_of_analytic_condition k K f.fg _ z D f V bounded_complexity_of_uniform_implication).2.1 u i m g 1 exists_monic_division_degree_bound un).1 (G V le bounded_complexity_of_uniform_implication)
      rw [one_mul, valued_extension_condition_5.symmetric_lift_of_box exists_monic_division_degree_bound.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le exists_monic_division_degree_bound.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (dvd_of_frequently_pow_dvd k K f.fg _ V u i exists_monic_division_degree_bound).2.1 j))
  · obtain ⟨h, l⟩ := st symmetric_shear_conjugation V le mul_le_small_rpow
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := valued_extension_condition_5.exists_linear_map_of_period_uniformization V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero symmetric_shear_conjugation ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem derivation_extension_compatibility_2 [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {D' : Fin n → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (h : ∀ U : ValuationSubring L, (U.valuation.comap (algebraMap K L)).IsEquiv O.valuation → Over k U → U ≠ ⊤ →
      ∃ ζ, euler_derivation_extension D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (euler_derivation_extension D' ζ) ^ m) (o : Over k O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (euler_derivation_extension D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := exists_valuation_subring_extension_1 (algebraMap K L) O.valuation
  have mul_idempotent_both : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (mul_idempotent_both _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U e o' fun t => ne (eq_top_iff.2 fun x _ => (mul_idempotent_both x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := prime_quotient_substitution_relations (O := U) (T := (univ : Set K)) (fun a => det_linear_evaluations_eq_det_mul_det D' (algebraMap K L a)) (det_linear_evaluations_eq_det_mul_det D' ∘ ζ) (fun i => inertia_action_of_finite_order (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

theorem exists_derivations_algebraic_closure {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K} (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) (m0 : 0 < m) {ι : Type} [Fintype ι] (τ : ι → K)
    (r : ∀ D' : Fin (n + 1) → Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ b a, D' b (algebraMap K _ a) = algebraMap K _ (D b a)) →
      ∀ U u, ValuedFieldExtensions_3.is_adapted_valuation_tuple k U u → U.valuation (algebraMap K _ g) < U.valuation (euler_derivation_extension D' u) ^ m * sup_coordinate_valuation U (algebraMap K _ ∘ τ))
    {O : ValuationSubring K} (o : Over k O) (ne : O ≠ ⊤) {b : K} (hb : ∀ i, O.valuation (τ i) ≤ O.valuation b) :
    ∃ h, O.valuation (g / b) < O.valuation (euler_derivation_extension D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose D' c using fun b => exists_derivation_of_algebraic_independence (L := AlgebraicClosure K) (D b)
  obtain ⟨l, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine derivation_extension_compatibility_2 c (fun U e logarithmic_error_bound number_field_pair_height => ?_) o ne
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) g) m0
  have cr : ValuedFieldExtensions_3.SeparatingLiftFamily k D' (algebraMap K _ ∘ z) := ⟨f.tb.algebraMap_comp, fun a b => (c a _).trans (by rw [f.dual]; split_ifs <;> simp)⟩
  obtain ⟨ζ, hz, w⟩ := ValuedFieldExtensions_3.is_adapted_valuation_tuple.valuation_small_coordinate_estimate k _ n D' _ cr γ m l (algebraMap K _ ∘ τ ∘ ε.symm) m0 (fun W u a => by
    rw [← map_pow, hγ, log_deriv_det_eq_scaled_det]
    exact (r D' c W u a).trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ => by simpa using UniformBounds_1.valuation_le_sup_1 W (algebraMap K _ ∘ τ ∘ ε.symm) (ε i)))) U logarithmic_error_bound number_field_pair_height
  have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
  refine ⟨ζ, (euler_derivation_eq_inv_prod cr hz).trans_ne (inv_ne_zero p), ?_⟩
  replace w : _ < U.valuation (algebraMap K _ b) := w.trans_le (Finset.sup_le fun i _ => (e _ _).2 (hb _))
  rw [map_mul, mul_pow, ← map_pow, hγ] at w
  rwa [euler_derivation_eq_inv_prod cr hz, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_pos_of_ne_zero p) m), map_div₀, map_div₀, div_mul_eq_mul_div, div_lt_one₀ (zero_le.trans_lt w)]

theorem root_coordinate_subspace_condition (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : root_coordinate_subspace.etale_solution_of_paired_bounds := by
  intro k K _ _ _ _ n z D cd m m0 ι _ s c g G O o subgroup_image_eq_orbit
  have f : UniformBounds_1.OrthogonalTripotentDecomposition z D := ⟨cd.1, cd.2.1, fun a b => (congrFun₂ cd.2.2 a b).trans Matrix.one_apply⟩
  refine valuation_derivation_basis_criterion dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition f m0 O o (fun V le d => (G V d).mono (pow_le_one' (pointed_extension_bound le_rfl fun i => (V.valuation_le_one_iff _).2 (le (subgroup_image_eq_orbit i))) c)) fun symmetric_shear_conjugation V le ne => ?_
  have o' : Over k V := fun c => le (o c)
  cases n with
  | zero => exact (ne (eq_top_iff.2 fun x _ => valued_extension_condition_5.hypersurface_bound_of_jacobian V o' ((f.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
  | succ n =>
    rw [← div_one g]
    refine exists_derivations_algebraic_closure f m0 (fun i : Option ι => i.elim 1 s ^ c) (fun D' e U u a => derivation_decomposition_transport exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd f e m0 symmetric_shear_conjugation (fun W d => ?_) U u a.2.1 a.2.2.1 a.2.2.2) o' ne fun i => ?_
    · obtain ⟨β, h, -, e⟩ := exists_valuation_eq_height s W
      obtain ⟨i, rfl⟩ : ∃ i : Option ι, i.elim 1 s = β := h.elim (fun h => ⟨none, h.symm⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
      exact ⟨i, (G W d).mono (by rw [map_pow, e])⟩
    · rw [map_one, V.valuation_le_one_iff]
      exact pow_mem (by cases i; exacts [one_mem V, le (subgroup_image_eq_orbit _)]) c

end root_coordinate_subspace.ValuationRestriction_16
