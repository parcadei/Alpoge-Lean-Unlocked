import P.PeriodLatticeTransform_M23627
import P.ExistsFiniteVanishingTest_M60826
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.PolynomialExpressionBoundMapOfMonomial_M06319

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.G
open Matrix MvPolynomial Filter Topology Set finite_scale_index.holds_after_finite_extension finite_scale_index.local_approximation_bound
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators vanishing_of_homogeneous_saturation exists_homogenization)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem div_eq_of_sub_lt_inv_sq {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : exists_intermediate_field_with_indep_generators θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem period_lattice_transform_mul_left {n m : ℕ} (H : transform_compatible n ℂ) (l : Option (Fin m) × Option (Fin m) → transform_compatible n ℂ) (η : Fin m → ℂ) :
    period_lattice_transform (fun a => H * l a) η = H * period_lattice_transform l η := by simp only [period_lattice_transform, Finset.mul_sum, mul_smul_comm]

abbrev Adj_101 (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def pairing_condition_of_abs_det_le {κ R : Type} [CommRing R] {n m : ℕ} (z : Adj_101 κ n m → R) : transform_compatible n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def adjoint_orbit_functions {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : transform_compatible n ℂ) : Set (Adj_101 κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * pairing_condition_of_abs_det_le z = 0 ∧ pairing_condition_of_abs_det_le z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem exists_equations_adjoint_orbit {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : transform_compatible n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (Adj_101 κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ adjoint_orbit_functions m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * pairing_condition_of_abs_det_le X : transform_compatible n (MvPolynomial (Adj_101 κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (pairing_condition_of_abs_det_le X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : transform_compatible n (MvPolynomial (Adj_101 κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (pairing_condition_of_abs_det_le X p q) = pairing_condition_of_abs_det_le z p q := fun p q => by
    simp only [pairing_condition_of_abs_det_le, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (pairing_condition_of_abs_det_le X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem flat_step_of_bounded_projectors {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem eval_eval_rename {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def normalized_coordinate_ratio {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : transform_compatible n ℂ) (l : ν → transform_compatible n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem mem_orbit_functions_iff {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : transform_compatible n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (normalized_coordinate_ratio x H l) r ∈ adjoint_orbit_functions m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * period_lattice_transform l fun i => r (.inl i)) = 0 ∧ (H * period_lattice_transform l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← period_lattice_transform_mul_left]; rfl
theorem homogeneous_relation_matrix {n : ℕ} {H π p : transform_compatible n ℂ} (d : H.det ≠ 0) (deformed_anticommutator : π * H * p = H * p) (cubic_parameter_bound : p * H⁻¹ * π = H⁻¹ * π) (Q u : transform_compatible n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : transform_compatible n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← determinant_product_equations_of_fintype, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, cubic_parameter_bound]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], unit_equation_ratio_height_le, deformed_anticommutator, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← bracket_quadratic_form_le]
      _ = π * H * p * Q := by rw [deformed_anticommutator]
      _ = π * (H * Q) := by rw [mul_assoc, ← bracket_quadratic_form_le, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [cubic_parameter_bound, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [definable_formula_exists_arrays, cubic_parameter_bound, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem polynomial_coordinate_relations {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → transform_compatible n ℂ} {prepend_coordinate_pair : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → transform_compatible n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • prepend_coordinate_pair k v) ∧ ∀ k, AnalyticAt ℂ (prepend_coordinate_pair k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (prepend_coordinate_pair k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (prepend_coordinate_pair k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', AnalyticFrameEquations Ω (fun (l : ν → transform_compatible n ℂ) v => normalized_coordinate_ratio (x v) (H v) l) prepend_coordinate_pair a' := by
  have ana_103 : ∀ l : ν → transform_compatible n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => normalized_coordinate_ratio (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, analytic_on_complex_ball.mul (g v u).2.2.1 (analytic_on_complex_ball.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (ana_103 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, deformed_anticommutator⟩ := g v u
    rw [fderiv_pi fun i => (ana_103 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((deformed_anticommutator k).2.1 o).trans (flat_step_of_bounded_projectors _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (prepend_coordinate_pair k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (deformed_anticommutator k).2.2, Sum.elim_inr,
        map_sum, map_mul, normalized_coordinate_ratio, flat_step_of_bounded_projectors, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, mixed_anticommutator_eq_scaled_delta, h_le_4472⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (flat_step_of_bounded_projectors _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, mixed_anticommutator_eq_scaled_delta, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_le_4472 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v mixed_anticommutator_eq_scaled_delta).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem exists_iterate_stable_prime_subset (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (t1 : SiegelGeometry.extension_elimination_condition) : polynomial_differentiability_condition_2 := by
  intro analytic_extension_theorem analytic_condition_of_graded_generators exists_congruent_lift_of_small_coordinates sec invariant_forms_comparison metric_condition_of_weighted_projectors rel eq_of_bottom_sequence as alg lv lie_compatible_arithmetic_action D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs V hV
  classical
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨hN, exists_bounded_integer_kernel_generators⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ bs.model
  obtain ⟨ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := n1 _ _ _ hN
  obtain ⟨s0, local_orbit_comparison⟩ := eq_of_bottom_sequence D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs
  replace alg := alg D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs
  have variable_degree_and_coeff_le : ∀ {Z}, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have valuation_subring_coordinate_criterion : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have transfer_definable_iff_from_distinguished_model : ∀ {W S}, IsLeast {S | period_function_space_2 D M S ∧ W ⊆ S} S → SiegelGeometry.F.local_derivation_defect D.X (exists_valuation_comparison_family θ) (period_function_space_2 D M) W =
      (SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) S : ℤ) - SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact fou_104 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, period_function_space_2 D M S → W ⊆ S → SiegelGeometry.F.local_derivation_defect D.X (exists_valuation_comparison_family θ) (period_function_space_2 D M) W ≤
      (SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) S : ℤ) - SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_loc_3120 : ∀ {W S}, SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W → SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) S → W ⊆ S →
      SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) S ≤ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((iterate_five_apply W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (RootCorootAxioms D.n) := Function.Surjective.countable (f := fun s : Finset (complex_coordinate_condition D.n ℚ) => Submodule.span ℚ (s : Set (complex_coordinate_condition D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, smo_100⟩ := exists_surjective_nat (RootCorootAxioms D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.lie_subspace_compatible U y ∧ S n = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := smo_100 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := eventually_constant_of_finite_range_1 𝒰 (fun n => SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) (W n)) (finite_Iic _) fun n => fou_104 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := eventually_constant_of_finite_range_1 𝒰 (fun n => SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) (S n)) (finite_Iic _) fun n => fou_104 _ _ (variable_degree_and_coeff_le (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := bot_lie_subspace_properties (variable_degree_and_coeff_le (op n).1.1 hy)
    have e := h_loc_3120 (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (map_mem_of_generators_mem LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have homogeneous_relation_matrix := aeval_mem_valuation_subring_2 (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ homogeneous_relation_matrix).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨homogeneous_relation_matrix, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hN.wf {Z | SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := map_zeta_ratio_inv_action.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, prepend_coordinate_pair, a, B, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := exists_congruent_lift_of_small_coordinates D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs c y₁ (variable_degree_and_coeff_le map_zeta_ratio_inv_action.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (determinant_product_equations_of_fintype ⟨ist_101 _ _ map_zeta_ratio_inv_action.1 (valuation_subring_coordinate_criterion g1), (map_zeta_ratio_inv_action.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := polynomial_bound_of_joint_filtration _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have exists_finite_valuation_neighborhood : ∀ {Z}, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((analytic_at_aeval (γ := fun v => θ (c.pt v)) (fun i => lift_compatibility_of_intertwining i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → transform_compatible D.n ℂ) (v : Fin c.N → ℂ) => normalized_coordinate_ratio (generator_of_polynomial_representation θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', AnalyticFrameEquations {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ prepend_coordinate_pair a' := polynomial_coordinate_relations _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (exists_finite_valuation_neighborhood (valuation_subring_coordinate_criterion g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := level_subgroup_of_matrix_and_polynomial z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y mixed_anticommutator_eq_scaled_delta).2.1] at y2 h_le_4472
      exact ⟨_, ⟨(c.bij.2 y mixed_anticommutator_eq_scaled_delta).1, y2⟩, h_le_4472⟩) fun v u => by
    obtain ⟨x0, x1, deformed_anticommutator, -, -, cubic_parameter_bound⟩ := polynomial_bound_of_joint_filtration v u.1 u.2
    have r := fun i => (lift_compatibility_of_intertwining i v u.1).div (lift_compatibility_of_intertwining c₀ v u.1) x0
    refine ⟨?_, x1, deformed_anticommutator, cubic_parameter_bound⟩
    rintro (_ | i)
    · exact (analytic_at_aeval (γ := fun v => exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [div_eq_of_sub_lt_inv_sq, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have vanish_of_mul_vec_eq_zero : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (variable_degree_and_coeff_le (op n).1.1 v.1) fun x => v.2 ⟨variable_degree_and_coeff_le (op n).1.1 v.1, x⟩⟩
  replace mul_106 := (mul_106 _ _ _ _ _ bs.model).2 c₀
  have mem_range_iff_mul_vec_eq : ∀ y ∈ D.X, θ y c₀ ≠ 0 → exists_intermediate_field_with_indep_generators θ c₀ y ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ V) → y ∈ V := fun y u v x =>
    (mul_106.1 V hV vanish_of_mul_vec_eq_zero).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (div_eq_of_sub_lt_inv_sq θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ adjoint_orbit_functions m (vanishing_of_homogeneous_saturation θ c₀ V) (D.exi_101 D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ column_condition D (c.pt (v ∘ Sum.inl)) (period_lattice_transform l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, deformed_anticommutator, cubic_parameter_bound, -⟩ := polynomial_bound_of_joint_filtration _ u x
    exact (mem_orbit_functions_iff.1 z).imp (mem_range_iff_mul_vec_eq _ (c.bij.1 _ u).1 x0) (homogeneous_relation_matrix x1 deformed_anticommutator cubic_parameter_bound _ _).1
  have G : ∀ n, SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) (W n) = w + 1 ∧ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → transform_compatible D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (complex_coordinate_condition D.n ℝ)), SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, column_condition D y (period_lattice_transform l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ adjoint_orbit_functions m (vanishing_of_homogeneous_saturation θ c₀ V) (D.exi_101 D.y₀) ∧
        ∀ i, exists_intermediate_field_with_indep_generators θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = exists_intermediate_field_with_indep_generators θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, spe_100⟩ => by
    obtain ⟨⟨U, y, o, logarithmic_error_bound_1⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := ite_101 _ (ist_101 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := ite_102 _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [valuation_subring_coordinate_criterion g1, u.1.1.1.1])
    have exists_subst_hom_preserving_constant := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs c (W n) _ c₀ U y (op n).1 map_ring_bifiltration_exp_mul_exp (fun u => by
      obtain ⟨Y, rfl | ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, v⟩ := lie_bracket_matrix_intertwine _ (op n).1 u
      · exact spe_100 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y mixed_anticommutator_eq_scaled_delta.1.1 x (mixed_anticommutator_eq_scaled_delta.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (mixed_anticommutator_eq_scaled_delta.1.2.trans inter_subset_right))
      have deformed_anticommutator := (iterate_five_apply _ (op n).1).2 Y mixed_anticommutator_eq_scaled_delta.1.1 x
      rw [transfer_definable_iff_from_distinguished_model (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (exists_subst_hom_preserving_constant ⟨u, z⟩)) o (logarithmic_error_bound_1 ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, h_mem_1711, j, s, a1, a2, a3, le_one_sub_inv_mul⟩ := sc
    obtain ⟨o', finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, -⟩ := lie_compatible_arithmetic_action D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 h_mem_1711).1) o
    have ch := invariant_forms_comparison D c _ _ o'
    rw [integral_polynomial_hypothesis_of_aux_conditions, ← (alg U y o).2, ← logarithmic_error_bound_1, e2, ← finite_prime_condition_of_max_valuation_diff, action_matrix_mul_vec] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have iterate_two_pow_le_ack := a1.continuousAt.eventually (exists_finite_valuation_neighborhood map_ring_bifiltration_exp_mul_exp _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @exists_subst_hom_preserving_constant (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.exi_101 D.y₀) p.1 p.2), _, map_ring_bifiltration_exp_mul_exp, exists_subst_hom_preserving_constant,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (iterate_two_pow_le_ack.and le_one_sub_inv_mul).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', bracket_quadratic_form_le, rfl⟩ := c1 x (variable_degree_and_coeff_le hV.1 u) z q
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := f2.subset ⟨u, logarithmic_error_bound_1.superset ⟨γ, h_mem_1711, x', bracket_quadratic_form_le, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨mixed_anticommutator_eq_scaled_delta, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := polynomial_bound_of_joint_filtration _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((analytic_on_complex_ball.mul (c2 _ a2).2.1 (analytic_on_complex_ball.exi_104 x.2.2.1 x.2.1)).mul (analytic_on_complex_ball.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, deformed_anticommutator, cubic_parameter_bound, -⟩ := polynomial_bound_of_joint_filtration _ u.1.1 (nz _ u.1.1 u.1.2)
    exact mem_orbit_functions_iff.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (homogeneous_relation_matrix x1 deformed_anticommutator cubic_parameter_bound _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' extend_with_witnesses G2 assemble_complex_blocks level_subgroup bounded_integral_relation_of_rational using G
  obtain ⟨j₀, hj⟩ := eventually_constant_of_finite_range_1 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := exists_finite_vanishing_test_1 (vanishing_of_homogeneous_saturation θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, exi_122, evr_100, blm_100, def_100, b, par_102, auxiliary_height_bound⟩ := analytic_family_algebraic_locus analytic_extension_theorem F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (exists_equations_adjoint_orbit m (vanishing_of_homogeneous_saturation θ c₀ V) (D.exi_101 D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨level_subgroup n u.1, ⟨(bounded_integral_relation_of_rational n u.1).self_of_nhds.1.1, fun z => (bounded_integral_relation_of_rational n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (bounded_integral_relation_of_rational n u.1).self_of_nhds.1.1).1, z⟩)⟩, (bounded_integral_relation_of_rational n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : SiegelGeometry.DifferentiablePointGerm β := differentiableOn_pi.1 evr_100.differentiableOn
  have analytic_at_orbit_coordinates : D.PowerSeriesIntegralModel fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (def_100 t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (def_100 t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (def_100 t u).1.1).1, t₀, exi_122, fun e => blm_100 (congrArg (exists_intermediate_field_with_indep_generators θ c₀) e)⟩
  have exists_theta_ne_zero := fun t u => (polynomial_bound_of_joint_filtration _ (def_100 t u).1.1 (def_100 t u).1.2).1
  obtain ⟨U, o, u1, mem_subfield_of_algebraic_sequence⟩ := as D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply bs _ c₀ analytic_at_orbit_coordinates exists_theta_ne_zero
  have exists_coordinate_slice_degree_lt_three : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = period_lattice_transform l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [period_lattice_transform, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : SiegelGeometry.DifferentiablePointGerm (SiegelGeometry.exists_uniform_residue_bound fun t => period_lattice_transform l₀ fun i => β t (.inr (.inl i))) := fun p => (exists_coordinate_slice_degree_lt_three p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analytic_at_aeval (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (evr_100 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have quadratic_form_comparison := mem_subfield_of_algebraic_sequence _ b (metric_condition_of_weighted_projectors D _ _ _ analytic_at_orbit_coordinates hq (fun t u => (zc l₀ _ (def_100 t u).1.1 (def_100 t u).1.2 (def_100 t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (complex_growth_of_finite_family _)).2 fun p => (exists_coordinate_slice_degree_lt_three p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, SiegelGeometry.exists_uniform_residue_bound]⟩)) par_102
  rw [Fintype.card_fin, r1 U _ o] at quadratic_form_comparison
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have add_le_mul_add_div : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (exists_intermediate_field_with_indep_generators θ c₀ p) (exists_intermediate_field_with_indep_generators θ c₀ q)) f = 0) ↔
      ∃ y, D.lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y} ∧ q ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) :=
    fun p u q v x y => by rw [div_eq_of_sub_lt_inv_sq, div_eq_of_sub_lt_inv_sq]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and auxiliary_height_bound).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, v⟩ := (u.2.and_eventually (bounded_integral_relation_of_rational n u.1)).exists
  have elimination_ideal := (c.bij.1 _ v.1.1).1
  have h_mem_1446 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_eval_rename _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_eval_rename _ _ f).trans ((hA _).2 (def_100 t₀ exi_122).2.1 f y)))
  have eventually_zero_of_wronskian_eq_zero : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (variable_degree_and_coeff_le (op n).1.1 v.1) fun x => v.2 ⟨variable_degree_and_coeff_le (op n).1.1 v.1, x⟩⟩
  have h_le_4370 : vanishingIdeal ℂ Y ≤ vanishing_of_homogeneous_saturation θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, symmetric_shear_conjugation, exists_congruent_lift_of_small_coordinates⟩ := exists_nonzero_rename_mem_ideal shifted_commutator_sandwich_eq_zero (mul_106.1 _ (op n).1 eventually_zero_of_wronskian_eq_zero).1 (left_lt_sup.2 nn) ((exists_bounded_integer_kernel_generators _ c₀ (op n).1 eventually_zero_of_wronskian_eq_zero).symm.trans u.1.1).le j₀
    refine symmetric_shear_conjugation (h_le_4472 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (exists_finite_valuation_neighborhood (extend_with_witnesses n u.1) _ v.1.1 v.1.2)) g fun x def_101 ist_100 matrix_criterion_of_valuation_reduction => (eval_rename j₀ (exists_intermediate_field_with_indep_generators θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => def_101.2 (G2 n u.1 ⟨(c.bij.1 _ def_101.1).1, z⟩)
    have z := zc _ x def_101.1 nz ist_100
    exact (show vanishing_of_homogeneous_saturation θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (exists_intermediate_field_with_indep_generators θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨assemble_complex_blocks n u.1 _ z.1 def_101.2 _ z.2, (polynomial_bound_of_joint_filtration _ def_101.1 nz).1⟩, rfl⟩) fun f y => y _ matrix_criterion_of_valuation_reduction) exists_congruent_lift_of_small_coordinates
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at elimination_ideal
  let 𝒞 := ⋃ y ∈ {y | D.lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y}},
    {Y | Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) Y}
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  have tot_100 : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : matrix_transformation_group D.n => arithmeticAction_1 γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (matrix_mul_action_eq_comp_apply _ _ _).symm.trans (by rw [inv_mul_cancel, one_matrix_action])⟩)
    fun y x => (ite_101 _ (ist_101 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have commuting_span_involution_bound : ∀ E, SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, spe_100⟩ 𝒟 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions => by
    obtain ⟨C, rfl | x, x'⟩ := local_orbit_comparison E _ e1 ((tot_100.mono finite_prime_condition_of_max_valuation_diff).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [valuation_subring_coordinate_criterion (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (finite_prime_condition_of_max_valuation_diff x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => integral_polynomial_hypothesis_of_aux_conditions y x fun z' => z ⟨variable_degree_and_coeff_le e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) spe_100, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := commuting_span_involution_bound _ (op n).1 eventually_zero_of_wronskian_eq_zero {C ∈ 𝒞 | b + w ≤ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) C} (sep_subset _ _) fun x x1 deformed_anticommutator => by
    have index_weight := variable_degree_and_coeff_le (op n).1.1 x1
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (y2 (exists_intermediate_field_with_indep_generators θ c₀ x) (mixed_anticommutator_eq_scaled_delta.subset fun f y => h_le_4370 y _ ⟨x, ⟨x1, deformed_anticommutator⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (mul_106.2 Q ((show vanishing_of_homogeneous_saturation θ c₀ D.X ≤ vanishing_of_homogeneous_saturation θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨variable_degree_and_coeff_le hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_mem_1446 z (definable_exists_finite_coefficient_data z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 bracket_quadratic_form_le
      ((bs.model.exists_bounded_eliminant_of_invariant_family x index_weight).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [exists_intermediate_field_with_indep_generators, Finset.prod_eq_zero_iff, deformed_anticommutator] using eva_104 _ y)⟩)
    have h_loc_6950 : x ∈ exists_homogenization D.X θ Q := ⟨index_weight, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (div_eq_of_sub_lt_inv_sq θ c₀ x).symm).trans (eva_104 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero deformed_anticommutator))⟩
    obtain ⟨C, c1, c2⟩ := commuting_span_involution_bound _ e1 ⟨x, h_loc_6950, deformed_anticommutator⟩ 𝒞 subset_rfl fun q map_zeta_ratio_inv_action determinant_product_equations_of_fintype => by
      have measure_normalization_constant := definable_exists_finite_coefficient_data (a := exists_intermediate_field_with_indep_generators θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, rfl⟩
      obtain ⟨y, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := (add_le_mul_add_div p elimination_ideal q map_zeta_ratio_inv_action.1 (hp ▸ h0 _ (hp ▸ elimination_ideal) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ elimination_ideal, z⟩)) determinant_product_equations_of_fintype).1 fun f y =>
        hp ▸ (y2 _ measure_normalization_constant).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((add_le_mul_add_div _ (analytic_at_orbit_coordinates.2.1 0 z0) _ (analytic_at_orbit_coordinates.2.1 t₀ exi_122) (exists_theta_ne_zero 0 z0) (exists_theta_ne_zero t₀ exi_122)).2
          ⟨_, o, subset_group_saturation _ _ rfl, subset_group_saturation _ _ (u1 t₀ exi_122)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (ite_101 _ (ist_101 _ _ hV.1 (alg U y def_101).1.1)).2.subset ⟨mem_range_iff_mul_vec_eq q map_zeta_ratio_inv_action.1 determinant_product_equations_of_fintype (h_mem_1446 _ measure_normalization_constant), matrix_criterion_of_valuation_reduction⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨def_101, ist_100⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (definable_formula_exists_arrays.trans ((exists_bounded_integer_kernel_generators _ c₀ e1 ⟨x, h_loc_6950, deformed_anticommutator⟩).trans (congrArg _ e2)).ge).trans (fou_104 _ _ c2)⟩, c2 h_loc_6950⟩
  obtain ⟨y, ⟨def_101, -⟩, integer_ring_criterion_of_saturation⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, def_101, rfl⟩ (integer_ring_criterion_of_saturation.1.2.trans inter_subset_right)
  have d2 := ((alg U y def_101).2.trans (r1 U y def_101))
  have d3 := u.1.1
  have analytic_complexity_bound := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C integer_ring_criterion_of_saturation.1.1 (curve_point_vanishing_of_fiber_hypotheses.ssubset_of_ne nn) (integer_ring_criterion_of_saturation.1.2.trans inter_subset_left)
    rw [transfer_definable_iff_from_distinguished_model (hS n)] at this
    omega
  exact ⟨y, def_101, h_loc_3120 (s0.1 _ (hS n).1.1) (alg U y def_101).1 ((hS n).2 ⟨⟨U, y, def_101, rfl⟩, integer_ring_criterion_of_saturation.1.2.trans inter_subset_right⟩) (by omega)⟩

end finite_scale_index.G
