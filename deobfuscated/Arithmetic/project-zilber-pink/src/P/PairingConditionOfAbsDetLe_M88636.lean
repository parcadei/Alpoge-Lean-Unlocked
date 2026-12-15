import P.PairingConditionOfAbsDetLe_M58197

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open Matrix MvPolynomial Filter Topology Set
open finite_scale_index.G (analytic_extension_condition_55 AnalyticFrameEquations analytic_family_algebraic_locus exists_finite_vanishing_test_1 exists_nonzero_rename_mem_ideal eventually_constant_of_finite_range_1 hom div_eq_of_sub_lt_inv_sq flat_step_of_bounded_projectors eval_eval_rename analytic_at_aeval complex_growth_of_finite_family)
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators vanishing_of_homogeneous_saturation exists_homogenization)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball)
variable {N : Type} [Fintype N] [DecidableEq N]

def period_lattice_transform {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem period_lattice_transform_mul_left {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    period_lattice_transform (fun a => H * l a) η = H * period_lattice_transform l η := by simp only [period_lattice_transform, Finset.mul_sum, mul_smul_comm]

abbrev Adj_101 (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def pairing_condition_of_abs_det_le {σ R : Type} [CommRing R] {m : ℕ} (z : Adj_101 σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def adjoint_orbit_functions {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (Adj_101 σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * pairing_condition_of_abs_det_le z = 0 ∧ pairing_condition_of_abs_det_le z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * pairing_condition_of_abs_det_le z = pairing_condition_of_abs_det_le z * ε}
theorem exists_equations_adjoint_orbit {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (Adj_101 σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ adjoint_orbit_functions e₀ m I π ε := by
  let P := MvPolynomial (Adj_101 σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * pairing_condition_of_abs_det_le X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (pairing_condition_of_abs_det_le X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * pairing_condition_of_abs_det_le X - pairing_condition_of_abs_det_le X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (pairing_condition_of_abs_det_le X p q) = pairing_condition_of_abs_det_le z p q := fun p q => by
    simp only [pairing_condition_of_abs_det_le, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def normalized_coordinate_ratio {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem mem_orbit_functions_iff {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (normalized_coordinate_ratio x H l) r ∈ adjoint_orbit_functions e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * period_lattice_transform l fun i => r (.inl i)) = 0 ∧ (H * period_lattice_transform l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * period_lattice_transform l fun i => r (.inl i)) = (H * period_lattice_transform l fun i => r (.inl i)) * ε := by
  rw [← period_lattice_transform_mul_left]; rfl
theorem homogeneous_relation_matrix {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (deformed_anticommutator : π * H * p = H * p) (cubic_parameter_bound : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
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

theorem polynomial_coordinate_relations {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {prepend_coordinate_pair : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • prepend_coordinate_pair k v) ∧ ∀ k, AnalyticAt ℂ (prepend_coordinate_pair k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (prepend_coordinate_pair k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (prepend_coordinate_pair k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', AnalyticFrameEquations Ω (fun (l : ν → Matrix N N ℂ) v => normalized_coordinate_ratio (x v) (H v) l) prepend_coordinate_pair a' := by
  have ana_103 : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => normalized_coordinate_ratio (x v) (H v) l i) v := fun l v u => by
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

def column_condition (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def ScaledLaurentMonomialData {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (prepend_coordinate_pair : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • prepend_coordinate_pair k v) ∧ ∀ k, AnalyticAt ℂ (prepend_coordinate_pair k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (prepend_coordinate_pair k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (prepend_coordinate_pair k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem countable_coordinate_family_bound (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (t1 : SiegelGeometry.extension_elimination_condition) (analytic_extension_theorem : analytic_extension_condition_55) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {period_function_space_2 : Set A → Prop} {lie_subspace_compatible : Λ → A → Prop} {ws : Λ → A → Set A}
    {mem_of_iterate_smul_relation : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion 𝒳 θ 𝒯) (h_loc_8291 : ∀ S, period_function_space_2 S ↔ ∃ U y, lie_subspace_compatible U y ∧ S = mem_of_iterate_smul_relation (ws U y)) (s0 : SiegelGeometry.F.zilber_pink_height_bound_2 𝒳 (exists_valuation_comparison_family θ) period_function_space_2)
    (local_orbit_comparison : ∀ W (𝒞 : Set (Set A)), SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, lie_subspace_compatible U y → SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (ws U y)) ∧ SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (exists_intermediate_field_with_indep_generators θ c₀ p) (exists_intermediate_field_with_indep_generators θ c₀ q)) f = 0) ↔ ∃ y, lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation {y} ∧ q ∈ mem_of_iterate_smul_relation (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, lie_subspace_compatible U y ∧ ∀ z ∈ mem_of_iterate_smul_relation (ws U y), z ∈ 𝒳 ∧ SiegelGeometry.HomogeneousEliminationData (θ y) (θ z)) (subgroup_image_eq_orbit : ∀ S, S ⊆ mem_of_iterate_smul_relation S)
    (lie_102 : ∀ U p, {y | lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation {y}}.Countable) (h_arg_12145 : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (lift_compatibility_of_intertwining : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (exists_congruent_lift_of_small_coordinates : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        ScaledLaurentMonomialData O (fun v => exists_intermediate_field_with_indep_generators θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) W → SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      lie_subspace_compatible U y → W ⊆ mem_of_iterate_smul_relation (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W) → κ)
      (s : (Fin (SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, column_condition (pl x) ε (period_lattice_transform l z) → x ∈ mem_of_iterate_smul_relation (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ analytic_on_complex_ball R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * period_lattice_transform l (η τ) = 0 ∧ period_lattice_transform l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * period_lattice_transform l (η τ) = period_lattice_transform l (η τ) * ε) ∧ ∀ i, exists_intermediate_field_with_indep_generators θ c₀ (pt (s τ)) (j i) = exists_intermediate_field_with_indep_generators θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, SiegelGeometry.DifferentiablePointGerm β → SiegelGeometry.DifferentiablePointGerm (SiegelGeometry.exists_uniform_residue_bound Q) → SiegelGeometry.complex_family_growth a (SiegelGeometry.exists_uniform_residue_bound Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ column_condition (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, lie_subspace_compatible U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, SiegelGeometry.complex_family_growth b (fun t => exists_intermediate_field_with_indep_generators θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, SiegelGeometry.F.domain_pair_condition 𝒳 (exists_valuation_comparison_family θ) period_function_space_2 V W → ∃ U ∈ 𝒰, ∃ y, lie_subspace_compatible U y ∧
      IsLeast {S | period_function_space_2 S ∧ W ⊆ S} (mem_of_iterate_smul_relation (ws U y)) := by
  classical
  obtain rfl : period_function_space_2 = fun S => ∃ U y, lie_subspace_compatible U y ∧ S = mem_of_iterate_smul_relation (ws U y) := _root_.funext fun S => propext (h_loc_8291 S)
  set period_function_space_2 := fun S => ∃ U y, lie_subspace_compatible U y ∧ S = mem_of_iterate_smul_relation (ws U y)
  obtain ⟨hN, exists_bounded_integer_kernel_generators⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ local_congruence_of_intertwining
  obtain ⟨ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := n1 _ _ _ hN
  have variable_degree_and_coeff_le : ∀ {Z}, SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have valuation_subring_coordinate_criterion : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have transfer_definable_iff_from_distinguished_model : ∀ {W S}, IsLeast {S | period_function_space_2 S ∧ W ⊆ S} S → SiegelGeometry.F.local_derivation_defect 𝒳 (exists_valuation_comparison_family θ) period_function_space_2 W =
      (SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) S : ℤ) - SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact fou_104 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, period_function_space_2 S → W ⊆ S → SiegelGeometry.F.local_derivation_defect 𝒳 (exists_valuation_comparison_family θ) period_function_space_2 W ≤
      (SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) S : ℤ) - SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_loc_3120 : ∀ {W S}, SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) W → SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) S → W ⊆ S →
      SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) S ≤ SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((iterate_five_apply W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, smo_100⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, lie_subspace_compatible U y ∧ S n = mem_of_iterate_smul_relation (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := smo_100 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := eventually_constant_of_finite_range_1 𝒰 (fun n => SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) (W n)) (finite_Iic _) fun n => fou_104 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := eventually_constant_of_finite_range_1 𝒰 (fun n => SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) (S n)) (finite_Iic _) fun n => fou_104 _ _ (variable_degree_and_coeff_le (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (variable_degree_and_coeff_le (op n).1.1 hy)
    have e := h_loc_3120 (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨homogeneous_relation_matrix, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨homogeneous_relation_matrix, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hN.wf {Z | SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := map_zeta_ratio_inv_action.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩ := exists_congruent_lift_of_small_coordinates y₁ (variable_degree_and_coeff_le map_zeta_ratio_inv_action.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (determinant_product_equations_of_fintype ⟨ist_101 _ _ map_zeta_ratio_inv_action.1 (valuation_subring_coordinate_criterion g1), (map_zeta_ratio_inv_action.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 add_le_mul_add_div using rel c₀
  have exists_finite_valuation_neighborhood : ∀ {Z}, SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (h_arg_12145.mem_nhds u) (((analytic_at_aeval (γ := fun v => θ (pt v)) (fun i => lift_compatibility_of_intertwining i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have vanish_of_mul_vec_eq_zero : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (variable_degree_and_coeff_le (op n).1.1 v.1) fun x => v.2 ⟨variable_degree_and_coeff_le (op n).1.1 v.1, x⟩⟩
  replace mul_106 := (mul_106 _ _ _ _ _ local_congruence_of_intertwining).2 c₀
  have mem_range_iff_mul_vec_eq : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → exists_intermediate_field_with_indep_generators θ c₀ y ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ V) → y ∈ V := fun y u v x =>
    (mul_106.1 V hV vanish_of_mul_vec_eq_zero).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (div_eq_of_sub_lt_inv_sq θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) (W n) = w + 1 ∧ SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, column_condition (pl y) ε (period_lattice_transform l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ analytic_on_complex_ball R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * period_lattice_transform l (η τ) = 0 ∧
        period_lattice_transform l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * period_lattice_transform l (η τ) = period_lattice_transform l (η τ) * ε) ∧
        ∀ i, exists_intermediate_field_with_indep_generators θ c₀ (pt (s τ)) (j i) = exists_intermediate_field_with_indep_generators θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, spe_100⟩ => by
    obtain ⟨⟨U, y, o, logarithmic_error_bound_1⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := ite_101 _ (ist_101 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := ite_102 _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [valuation_subring_coordinate_criterion g1, u.1.1.1.1])
    have exists_subst_hom_preserving_constant := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 map_ring_bifiltration_exp_mul_exp (fun u => by
      obtain ⟨Y, rfl | ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, v⟩ := lie_bracket_matrix_intertwine _ (op n).1 u
      · exact spe_100 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y mixed_anticommutator_eq_scaled_delta.1.1 x (mixed_anticommutator_eq_scaled_delta.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (mixed_anticommutator_eq_scaled_delta.1.2.trans inter_subset_right))
      have deformed_anticommutator := (iterate_five_apply _ (op n).1).2 Y mixed_anticommutator_eq_scaled_delta.1.1 x
      rw [transfer_definable_iff_from_distinguished_model (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (exists_subst_hom_preserving_constant ⟨u, z⟩)) o (logarithmic_error_bound_1 ▸ sub)
    rw [e1, ← (alg U y o).2, ← logarithmic_error_bound_1, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, le_one_sub_inv_mul⟩ := sc
    refine ⟨l, j, s, η, R, _, map_ring_bifiltration_exp_mul_exp, polynomial_bound_of_joint_filtration _ a2 fun z => a3 (exists_subst_hom_preserving_constant ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (exists_finite_valuation_neighborhood map_ring_bifiltration_exp_mul_exp _ a2 a3)).and le_one_sub_inv_mul⟩
    obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := f2.subset ⟨u, c1 x (variable_degree_and_coeff_le hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨mixed_anticommutator_eq_scaled_delta, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' extend_with_witnesses G2 assemble_complex_blocks level_subgroup bounded_integral_relation_of_rational using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff level_subgroup_of_matrix_and_polynomial).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨continuous_polynomial_of_lie_reduction, h_loc_24446, σ, _, e, x₀, H, prepend_coordinate_pair, a, B, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := determinant_bounds_of_local_subgroups O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => normalized_coordinate_ratio (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', AnalyticFrameEquations O φ prepend_coordinate_pair a' := polynomial_coordinate_relations _ h_loc_24446 matrix_bound_of_auxiliary_estimates fun v u => (local_valuation_bound_holds_2 v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have commute_ad : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    exists_intermediate_field_with_indep_generators θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (local_valuation_bound_holds_2 _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ adjoint_orbit_functions e m (vanishing_of_homogeneous_saturation θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ column_condition (pl (pt (v ∘ Sum.inl))) ε (period_lattice_transform l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩, -, x1, -⟩ := local_valuation_bound_holds_2 _ u
    refine (mem_orbit_functions_iff.1 z).imp (fun z => mem_range_iff_mul_vec_eq _ (mem _ (continuous_polynomial_of_lie_reduction _ u).1) (continuous_polynomial_of_lie_reduction _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (homogeneous_relation_matrix x1 deformed_anticommutator cubic_parameter_bound _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, delta_le_initial_mul_pow_two, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have valuation_normalization_condition := fun n u (v : s₀ n 0 ∈ O) => (bounded_integral_relation_of_rational n u).and ((level_subgroup n u).1.continuousAt.eventually (h_loc_24446.mem_nhds v))
  obtain ⟨j₀, hj⟩ := eventually_constant_of_finite_range_1 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := exists_finite_vanishing_test_1 (vanishing_of_homogeneous_saturation θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, exi_122, evr_100, blm_100, def_100, b, par_102, auxiliary_height_bound⟩ := analytic_family_algebraic_locus analytic_extension_theorem F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (exists_equations_adjoint_orbit e m (vanishing_of_homogeneous_saturation θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := level_subgroup n u.1.1
      have x := (local_valuation_bound_holds_2 _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (analytic_on_complex_ball.mul a3 fun p q => (analytic_on_complex_ball.exi_104 x.2.1 x.1 p q).comp a1).mul (analytic_on_complex_ball.const _) p.1 p.2]), u.1.2, (valuation_normalization_condition n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩, -, x1, -⟩ := local_valuation_bound_holds_2 _ v.2
      refine ⟨mem_orbit_functions_iff.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (continuous_polynomial_of_lie_reduction _ v.2).2⟩, x0.symm⟩, (homogeneous_relation_matrix x1 deformed_anticommutator cubic_parameter_bound _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (local_valuation_bound_holds_2 _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) delta_le_initial_mul_pow_two).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : SiegelGeometry.DifferentiablePointGerm β := differentiableOn_pi.1 evr_100.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have exists_theta_ne_zero := fun t u => continuous_polynomial_of_lie_reduction _ (def_100 t u).1
  rw [commute_ad _ _ (def_100 0 z0).1, commute_ad _ _ (def_100 t₀ exi_122).1] at blm_100 auxiliary_height_bound
  have exists_coordinate_slice_degree_lt_three : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = period_lattice_transform l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [period_lattice_transform, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : SiegelGeometry.DifferentiablePointGerm (SiegelGeometry.exists_uniform_residue_bound fun t => period_lattice_transform l₀ fun i => β t (.inr (.inl i))) := fun p => (exists_coordinate_slice_degree_lt_three p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analytic_at_aeval (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (evr_100 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, mem_subfield_of_algebraic_sequence⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (complex_growth_of_finite_family _)).2 fun p => (exists_coordinate_slice_degree_lt_three p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, SiegelGeometry.exists_uniform_residue_bound]⟩)
    (fun t u => ⟨exists_theta_ne_zero t u, (zc l₀ _ (def_100 t u).1 (def_100 t u).2).2⟩) ⟨t₀, exi_122, fun e => blm_100 (congrArg (exists_intermediate_field_with_indep_generators θ c₀) e)⟩
  have quadratic_form_comparison := mem_subfield_of_algebraic_sequence b fun i => (par_102 i).imp fun f x => ⟨x.1, fun t u => by simpa only [commute_ad _ _ (def_100 t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at quadratic_form_comparison
  refine ⟨U, (P.and auxiliary_height_bound).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, v, distinguished_relation_term_1⟩ := (u.2.and_eventually (valuation_normalization_condition n u.1.1 u.1.2)).exists
  rw [commute_ad _ (s n τ) distinguished_relation_term_1] at y2
  replace u := u.1
  have elimination_ideal : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (continuous_polynomial_of_lie_reduction _ distinguished_relation_term_1).2
  have h_mem_1446 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_eval_rename _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_eval_rename _ _ f).trans ((hA _).2 (commute_ad _ _ (def_100 t₀ exi_122).1 ▸ (def_100 t₀ exi_122).2.1 :) f y)))
  have eventually_zero_of_wronskian_eq_zero : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (variable_degree_and_coeff_le (op n).1.1 v.1) fun x => v.2 ⟨variable_degree_and_coeff_le (op n).1.1 v.1, x⟩⟩
  have h_le_4370 : vanishingIdeal ℂ Y ≤ vanishing_of_homogeneous_saturation θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, symmetric_shear_conjugation, exists_congruent_lift_of_small_coordinates⟩ := exists_nonzero_rename_mem_ideal shifted_commutator_sandwich_eq_zero (mul_106.1 _ (op n).1 eventually_zero_of_wronskian_eq_zero).1 (left_lt_sup.2 nn) ((exists_bounded_integer_kernel_generators _ c₀ (op n).1 eventually_zero_of_wronskian_eq_zero).symm.trans u.1.1).le j₀
    refine symmetric_shear_conjugation (h_le_4472 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((exists_finite_valuation_neighborhood (extend_with_witnesses n u.1) _ v.1.1 v.1.2).and (h_loc_24446.mem_nhds distinguished_relation_term_1))) g fun x def_101 ist_100 matrix_criterion_of_valuation_reduction => (congrArg (fun y => eval (y ∘ j₀) g) (commute_ad _ x def_101.2)).trans
        ((eval_rename j₀ (exists_intermediate_field_with_indep_generators θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x def_101.2 ist_100
    exact (show vanishing_of_homogeneous_saturation θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (exists_intermediate_field_with_indep_generators θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨assemble_complex_blocks n u.1 _ z.1 def_101.1.2 _ z.2, (continuous_polynomial_of_lie_reduction _ def_101.2).2⟩, rfl⟩) fun f y => y _ (commute_ad _ x def_101.2 ▸ matrix_criterion_of_valuation_reduction)) exists_congruent_lift_of_small_coordinates
  generalize pt (s n τ ∘ Sum.inl) = p at elimination_ideal p0 y2
  let 𝒞 := ⋃ y ∈ {y | lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation {y}},
    {Y | Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ mem_of_iterate_smul_relation (ws U y)) Y}
  have tot_100 : 𝒞.Countable := Countable.biUnion (lie_102 U p)
    fun y x => (ite_101 _ (ist_101 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have commuting_span_involution_bound : ∀ E, SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, spe_100⟩ 𝒟 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions => by
    obtain ⟨C, rfl | x, x'⟩ := local_orbit_comparison E _ e1 ((tot_100.mono finite_prime_condition_of_max_valuation_diff).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [valuation_subring_coordinate_criterion (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (finite_prime_condition_of_max_valuation_diff x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => integral_polynomial_hypothesis_of_aux_conditions y x fun z' => z ⟨variable_degree_and_coeff_le e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) spe_100, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := commuting_span_involution_bound _ (op n).1 eventually_zero_of_wronskian_eq_zero {C ∈ 𝒞 | b + w ≤ SiegelGeometry.F.dim 𝒳 (exists_valuation_comparison_family θ) C} (sep_subset _ _) fun x x1 deformed_anticommutator => by
    have index_weight := variable_degree_and_coeff_le (op n).1.1 x1
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (y2 (exists_intermediate_field_with_indep_generators θ c₀ x) (mixed_anticommutator_eq_scaled_delta.subset fun f y => h_le_4370 y _ ⟨x, ⟨x1, deformed_anticommutator⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (mul_106.2 Q ((show vanishing_of_homogeneous_saturation θ c₀ 𝒳 ≤ vanishing_of_homogeneous_saturation θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨variable_degree_and_coeff_le hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_mem_1446 z (definable_exists_finite_coefficient_data z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 bracket_quadratic_form_le
      ((local_congruence_of_intertwining.exists_bounded_eliminant_of_invariant_family x index_weight).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [exists_intermediate_field_with_indep_generators, Finset.prod_eq_zero_iff, deformed_anticommutator] using eva_104 _ y)⟩)
    have h_loc_6950 : x ∈ exists_homogenization 𝒳 θ Q := ⟨index_weight, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (div_eq_of_sub_lt_inv_sq θ c₀ x).symm).trans (eva_104 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero deformed_anticommutator))⟩
    obtain ⟨C, c1, c2⟩ := commuting_span_involution_bound _ e1 ⟨x, h_loc_6950, deformed_anticommutator⟩ 𝒞 subset_rfl fun q map_zeta_ratio_inv_action determinant_product_equations_of_fintype => by
      have measure_normalization_constant := definable_exists_finite_coefficient_data (a := exists_intermediate_field_with_indep_generators θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, rfl⟩
      obtain ⟨y, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := (add_le_mul_add_div U p elimination_ideal q map_zeta_ratio_inv_action.1 p0 determinant_product_equations_of_fintype).1 fun f y => (y2 _ measure_normalization_constant).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((add_le_mul_add_div U _ (mem _ (exists_theta_ne_zero 0 z0).1) _ (mem _ (exists_theta_ne_zero t₀ exi_122).1) (exists_theta_ne_zero 0 z0).2 (exists_theta_ne_zero t₀ exi_122).2).2 ⟨_, o, subgroup_image_eq_orbit _ rfl, subgroup_image_eq_orbit _ (u1 t₀ exi_122)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (ite_101 _ (ist_101 _ _ hV.1 (alg U y def_101).1.1)).2.subset ⟨mem_range_iff_mul_vec_eq q map_zeta_ratio_inv_action.1 determinant_product_equations_of_fintype (h_mem_1446 _ measure_normalization_constant), matrix_criterion_of_valuation_reduction⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨def_101, ist_100⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (definable_formula_exists_arrays.trans ((exists_bounded_integer_kernel_generators _ c₀ e1 ⟨x, h_loc_6950, deformed_anticommutator⟩).trans (congrArg _ e2)).ge).trans (fou_104 _ _ c2)⟩, c2 h_loc_6950⟩
  obtain ⟨y, ⟨def_101, -⟩, integer_ring_criterion_of_saturation⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, def_101, rfl⟩ (integer_ring_criterion_of_saturation.1.2.trans inter_subset_right)
  have d2 := (alg U y def_101).2
  have d3 := u.1.1
  have analytic_complexity_bound := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C integer_ring_criterion_of_saturation.1.1 (curve_point_vanishing_of_fiber_hypotheses.ssubset_of_ne nn) (integer_ring_criterion_of_saturation.1.2.trans inter_subset_left)
    rw [transfer_definable_iff_from_distinguished_model (hS n)] at this
    omega
  exact ⟨y, def_101, h_loc_3120 (s0.1 _ (hS n).1.1) (alg U y def_101).1 ((hS n).2 ⟨⟨U, y, def_101, rfl⟩, integer_ring_criterion_of_saturation.1.2.trans inter_subset_right⟩) (by omega)⟩

end ArithmeticMatrix.G
