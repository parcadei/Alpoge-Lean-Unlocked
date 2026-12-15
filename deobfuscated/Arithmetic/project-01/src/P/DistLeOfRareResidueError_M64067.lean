import P.ExistsUniformBoundOfSmallSqIntegral_M73019
import P.ContDiffAtSmulFderivApply_M58052
import P.WeightedIrreducibilityBounds_M34828

set_option autoImplicit false
noncomputable section
namespace rational_transform_condition_1.RecursiveDegreeBounds
open MvPolynomial Filter DynamicalSetting_1 Ana_100.A estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions
open evaluation_unit_subgroup.PolynomialLocusMeasures (IsSymplecticLatticeComparison integral_matrix_candidates has_normalized_inverse_data)
open estimate_le_of_index_le (BoundedProjectionData polynomial_substitution_condition_20 eventually_root_algebra_compatible)
section
variable {ι κ α : Type}
def ind_102 (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : PadicComplexValuation κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, BoundedProjectionData n T S ∧ (∃ y, y ∈ S) ∧ estimate_le_of_index_le.root_algebra_compatibility n (insert x S)

theorem snd (finite_condition_of_controlled_fibers : polynomial_substitution_condition_20) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, ind_102 n T x) : has_normalized_inverse_data c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (finite_condition_of_controlled_fibers _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem exists_generic_point_of_irreducible (P : Ideal (PadicComplexValuation ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y = P := by
  let f : PadicComplexValuation ι →ₐ[ℂ] FractionRing (PadicComplexValuation ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := PadicComplexValuation ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def coordinate_sublattice_2 : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), Closed_1 U Z → ∀ᶠ b in atTop, BoundedProjectionData b U Z
theorem tendsto_of_completion_fixed (dom : local_conjugate_weight_compatibility) (ideal_prime_condition_of_absolute_value : eventually_root_algebra_compatible) (cs : coordinate_sublattice_2) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → PadicComplexValuation ι) (w : PadicComplexValuation ι) (x : κ → ℂ) : ∀ᶠ n in atTop, ind_102 n ((· ∘ π) '' integral_matrix_candidates q w) x := by
  by_cases h : x ∈ IsSymplecticLatticeComparison ((· ∘ π) '' integral_matrix_candidates q w)
  swap
  · simp only [IsSymplecticLatticeComparison, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (PadicComplexValuation ι) := ⟨⟨{F | ∃ f : PadicComplexValuation κ, eval x f ≠ 0 ∧ ∀ y ∈ integral_matrix_candidates q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, analytic_comparison_of_trace⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (integral_matrix_candidates q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace analytic_comparison_of_trace := Set.disjoint_left.1 analytic_comparison_of_trace
  obtain ⟨Ω, _, _, y, rfl⟩ := exists_generic_point_of_irreducible P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : PadicComplexValuation ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : PadicComplexValuation ι) / aeval y (1 : PadicComplexValuation ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : integral_matrix_candidates q w ∈ gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => analytic_comparison_of_trace m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v wed_100 => wed_100.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' integral_matrix_candidates q w | ∀ A ∈ (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y ∘ π) : Set (PadicComplexValuation κ)), eval u A = 0} ∈ gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (ideal_prime_condition_of_absolute_value κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine analytic_comparison_of_trace (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem dist_le_of_rare_residue_error {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → PadicComplexValuation ι) (w : PadicComplexValuation ι)
    (b : has_normalized_inverse_data c ((· ∘ (f ∘ π ∘ e)) '' integral_matrix_candidates (fun a => rename f (q a)) (rename f w))) : has_normalized_inverse_data c ((· ∘ π) '' integral_matrix_candidates q w) := by
  have m : ∀ z, z ∈ integral_matrix_candidates (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ integral_matrix_candidates q w := fun z => by simp only [integral_matrix_candidates, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev BoundedLatticePairs (n : ℕ) := Fin n → Option (Fin n)
abbrev ExtendedLieSubalgebraData (n : ℕ) := BoundedLatticePairs n × BoundedLatticePairs n ⊕ BoundedLatticePairs n ⊕ Fin n
def reindexed_coordinate_locus {n : ℕ} (v : ExtendedLieSubalgebraData n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' integral_matrix_candidates (fun w => coefficient_ratio_formula fun w' => v (.inl (w, w'))) (coefficient_ratio_formula ((v ∘ .inr) ∘ .inl))
def IterateGrowthBounds {n : ℕ} (b : ℕ) (v : ExtendedLieSubalgebraData n → ℂ) : Prop := ∀ π, ind_102 b (reindexed_coordinate_locus v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : NormalLevelSubgroup) (E : estimate_le_of_index_le.phase_coefficient_condition.polynomial_elimination_hypothesis) {Γ : BoundedCoefficientFamily} {N n : Γ.α → ℕ}
include K
theorem rational_box_approximation_of_coordinates (hN : GeometricallyPrimeLinearPresentation Γ N) {v : ∀ a, ExtendedLieSubalgebraData (N a) → ℂ} (wed_100 : complex_coordinate_condition Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : IsHypersurfacePresentation Γ π) : RationalBoxApproximation Γ fun a => reindexed_coordinate_locus (v a) (π a) := by
  have t := analytic_relation_fraction K hN
  have mem_103 : SelfAdjointLieProjection Γ fun a => BoundedLatticePairs (N a) := ((K.prime_power_move_estimate Γ _ (fun _ => Unit) N).2.2.1 ((K.prime_power_move_estimate Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := stable_under_fiber_extension K Γ fun a => Fin (N a)
  have tez_100 := eq_of_pairing_eq_on_submodule K (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.prime_power_move_estimate ((Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a)).reindex_sigma_of_admissible fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (map_polynomial_coefficients_2 K tez_100 (map_polynomial_coefficients_2 K w hπ :) :)
    (is_hypersurface_presentation_snd K (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (is_term_of_coordinate_selection K tez_100 (torsion_valuation_of_unit_order K Γ fun a => Fin (N a)) d :)
  have u := eq_of_pairing_eq_on_submodule K Γ fun a => BoundedLatticePairs (N a)
  have u1 := eq_of_pairing_eq_on_submodule K (Γ.reindex_sigma_of_admissible fun a => BoundedLatticePairs (N a)) fun z => BoundedLatticePairs (N z.1)
  have c : complex_coordinate_condition (Γ.reindex_sigma_of_admissible fun a => BoundedLatticePairs (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (is_term_of_coordinate_selection K u1 (coordinate_condition_comp K u (estimate_le_of_index_le.PolynomialSpecialization_3.eigenvalue_valuation_eq_of_integral_left_mul K wed_100 :) :) (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K u1 (is_hypersurface_presentation_snd K Γ fun a => BoundedLatticePairs (N a)) :) (is_hypersurface_presentation_snd K (Γ.reindex_sigma_of_admissible fun a => BoundedLatticePairs (N a)) fun z => BoundedLatticePairs (N z.1)) :) :)
  have q : estimate_le_of_index_le.PolynomialSpecialization_3.indexed_substitution_condition Γ fun a w => coefficient_ratio_formula fun w' => v a (.inl (w, w')) := ((K.cont_diff_and_polynomial_of_linear_generators _ _ (self_adjoint_lie_projection_reindex K u t :)).1 _ (map_polynomial_coefficients_2 K u hN :)).2.1 _ c
  have r := ((K.cont_diff_and_polynomial_of_linear_generators _ _ t).1 _ hN).2.1 _ (estimate_le_of_index_le.PolynomialSpecialization_3.eigenvalue_valuation_eq_of_integral_left_mul K (estimate_le_of_index_le.PolynomialSpecialization_3.exists_bounded_monomial_representation K wed_100 :) :)
  have s : RationalBoxApproximation Γ fun a => integral_matrix_candidates (fun w => coefficient_ratio_formula fun w' => v a (.inl (w, w'))) (coefficient_ratio_formula ((v a ∘ .inr) ∘ .inl)) :=
    (ana_103 K (definable_forall_sigma K (self_adjoint_lie_projection_reindex K w mem_103 :) (eq K (estimate_le_of_index_le.PolynomialSpecialization_3.aeval_ad_mul_vec_eq_zero_descends K t q :) (adjoint_relation_of_comparison K _))) (not_adjoint_spectral_of_saturation K (eq K r.2 (adjoint_relation_of_comparison K _))) :)
  exact estimate_le_of_index_le.PolynomialMonomial_1.compatible_lift_of_unit_eval K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem definable_polynomial_system {κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (κ a)] [∀ a, Fintype (κ a)] (t : SelfAdjointLieProjection Γ κ) (hn : GeometricallyPrimeLinearPresentation Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : RationalBoxApproximation Γ T) {x : ∀ a, κ a → ℂ} (hx : complex_coordinate_condition Γ x) :
    DefinableFormula Γ fun a => ind_102 (n a) (T a) (x a) := by
  refine definable_formula_or_1 K (estimate_le_of_index_le.PolynomialSpecialization_3.definable_exists_bounded_degree K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ estimate_le_of_index_le.root_algebra_compatibility (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := self_adjoint_lie_projection_reindex K m t
    exact (ana_103 K (definable_formula_forall_complex_family K t' (res_100 K (pS K m hT :) (eq K hA.2 (adjoint_relation_of_comparison K _)))) (not_adjoint_spectral_of_saturation K (eq K (flat_step_of_bounded_projectors K t' hA (coordinate_condition_comp K m hx :) :) (adjoint_relation_of_comparison K _))) :)
  · have t' := self_adjoint_lie_projection_reindex K m t
    have w := stable_under_fiber_extension K Δ fun b => κ (σ b)
    have s : RationalBoxApproximation Δ fun b => insert (x (σ b)) (S b) := (definable_formula_or_1 K (valuation_eq_complexity K (self_adjoint_lie_projection_reindex K w t' :) (torsion_valuation_of_unit_order K Δ fun b => κ (σ b)) (coordinate_condition_comp K w (coordinate_condition_comp K m hx :) :) :) hS :)
    exact (ana_103 K (exists_complex_absolute_value K t' hS) (estimate_le_of_index_le.PolynomialSpecialization_3.minimal_relation_of_independent_eval K t' E (map_polynomial_coefficients_2 K m hn :) s) :)
theorem definable_iterate_growth_bounds (hN : GeometricallyPrimeLinearPresentation Γ N) (hn : GeometricallyPrimeLinearPresentation Γ n) {v : ∀ a, ExtendedLieSubalgebraData (N a) → ℂ} (wed_100 : complex_coordinate_condition Γ v) : DefinableFormula Γ fun a => IterateGrowthBounds (n a) (v a) := by
  have t := analytic_relation_fraction K hN
  have u := eq_of_pairing_eq_on_submodule K Γ fun a => Fin (N a) → Fin (N a)
  have v' := coordinate_condition_comp K u wed_100
  exact (definable_forall_sigma K (((K.prime_power_move_estimate Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (definable_polynomial_system K E (self_adjoint_lie_projection_reindex K u t :) (map_polynomial_coefficients_2 K u hn :) (rational_box_approximation_of_coordinates K (map_polynomial_coefficients_2 K u hN :) v' (is_hypersurface_presentation_snd K Γ fun a => Fin (N a) → Fin (N a)) :)
    (estimate_le_of_index_le.PolynomialSpecialization_3.exists_bounded_monomial_representation K (estimate_le_of_index_le.PolynomialSpecialization_3.exists_bounded_monomial_representation K v' :) :) :) :)

theorem exists_bounded_graph_polynomials (L : ArithmeticGraphSystem) (dom : local_conjugate_weight_compatibility) (finite_condition_of_controlled_fibers : polynomial_substitution_condition_20) (ideal_prime_condition_of_absolute_value : eventually_root_algebra_compatible) (cs : coordinate_sublattice_2) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → PadicComplexValuation (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → has_normalized_inverse_data c ((· ∘ π) '' integral_matrix_candidates q w) := by
  have hN : GeometricallyPrimeLinearPresentation (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have wed_100 : complex_coordinate_condition (top L) fun a (i : ExtendedLieSubalgebraData a.1) => a.2 (period_endomorphism_algebra.cd i) := K.homogeneous_term_weight.2.2.1 ((top L).reindex_sigma_of_admissible fun a => ExtendedLieSubalgebraData a.1) (fun z => period_endomorphism_algebra.cd z.2) (is_hypersurface_presentation_snd K (top L) fun a => ExtendedLieSubalgebraData a.1)
  have u := eq_of_pairing_eq_on_submodule K (top L) fun _ => ℕ
  have f : DefinableFormula ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun z => IterateGrowthBounds z.2 (z.1.2 ∘ (period_endomorphism_algebra.cd : ExtendedLieSubalgebraData z.1.1 → ℕ)) := (definable_iterate_growth_bounds K E (map_polynomial_coefficients_2 K u hN :) (is_hypersurface_presentation_snd K (top L) fun _ => ℕ) (coordinate_condition_comp K u wed_100 :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), IterateGrowthBounds b (t ∘ (period_endomorphism_algebra.cd : ExtendedLieSubalgebraData k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have commuting_span_involution_bound : ∀ (k : ℕ) (v : ExtendedLieSubalgebraData k → ℂ), ∃ b, IterateGrowthBounds b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (tendsto_of_completion_fixed dom ideal_prime_condition_of_absolute_value cs π _ _ _ : ∀ᶠ b in atTop, ind_102 b (reindexed_coordinate_locus v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (commuting_span_involution_bound k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd finite_condition_of_controlled_fibers fun x => ?_⟩
  have p := (K.cont_diff_and_polynomial_of_linear_generators (top L) (fun a => Fin a.1) (analytic_relation_fraction K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : BoundedLatticePairs n → ℂ, w = coefficient_ratio_formula c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : BoundedLatticePairs n × BoundedLatticePairs n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (coefficient_ratio_formula fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (period_endomorphism_algebra.cd : ExtendedLieSubalgebraData n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp period_endomorphism_algebra.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : integral_matrix_candidates q (coefficient_ratio_formula c') = integral_matrix_candidates (fun w => coefficient_ratio_formula fun w' => d (w, w')) (coefficient_ratio_formula c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : ArithmeticGraphSystem) (dom : local_conjugate_weight_compatibility) (finite_condition_of_controlled_fibers : polynomial_substitution_condition_20) (ideal_prime_condition_of_absolute_value : eventually_root_algebra_compatible) (cs : coordinate_sublattice_2) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → PadicComplexValuation ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → has_normalized_inverse_data c ((· ∘ π) '' integral_matrix_candidates q w) := by
  refine (exists_bounded_graph_polynomials K E L dom finite_condition_of_controlled_fibers ideal_prime_condition_of_absolute_value cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact dist_le_of_rare_residue_error f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end rational_transform_condition_1.RecursiveDegreeBounds
