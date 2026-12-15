import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def GeneratedDegreeBound (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem GeneratedDegreeBound.const (c : ℂ) : GeneratedDegreeBound a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem GeneratedDegreeBound.exists_complex_lattice_realization (i : σ) : GeneratedDegreeBound 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem GeneratedDegreeBound.mono (h : GeneratedDegreeBound a F) (e : a ≤ b) : GeneratedDegreeBound b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem GeneratedDegreeBound.mul (h : GeneratedDegreeBound a F) (h' : GeneratedDegreeBound b F') : GeneratedDegreeBound (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem GeneratedDegreeBound.pol_100 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, GeneratedDegreeBound a (H i)) : GeneratedDegreeBound a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem GeneratedDegreeBound.witt_filtration_finset_prod {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, GeneratedDegreeBound a (H i)) : GeneratedDegreeBound (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem GeneratedDegreeBound.exists_dual_coordinate_expansion {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, GeneratedDegreeBound a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : GeneratedDegreeBound a fun x => φ (A x) := by
  classical
  have := GeneratedDegreeBound.pol_100 fun i => GeneratedDegreeBound.pol_100 fun j => (h i j).mul (GeneratedDegreeBound.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem subspace_bound_of_scalar_bounds {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), GeneratedDegreeBound a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      GeneratedDegreeBound ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact GeneratedDegreeBound.pol_100 fun s => ((GeneratedDegreeBound.const (a := 0) _).mul (GeneratedDegreeBound.witt_filtration_finset_prod fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, wed_100⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (wed_100.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def BlockNormalFormConditions (ι : Type) (δ : ℕ) (U : Submodule ℂ (upper_half_plane_relation (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ double_block_equiv (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ P ∈ 𝒬, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) P = 0) ↔ transfer_invariant_valuation_predicate T ∈ U

theorem block_normal_form_of_small_range (l : ComplexMatrixIdentities) (ι : Type) {𝔥 : Lie (g + r)} {y : WittCoordinateLift (g + r)} (a : SmallRangeSequence 𝔥 y) :
    BlockNormalFormConditions ι ((4 * ((g + r) * (g + r)) + 1) * 2) (exists_uniform_bound_of_small_sq_integral 𝔥) := by
  let p : (ι ⊕ double_block_equiv (g + r) → ℂ) → WittCoordinateLift (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have h_loc_18633 : ∀ i j, GeneratedDegreeBound 1 fun x => derivation_to_triples (p x) i j := by
    rintro i (j | j)
    · exact GeneratedDegreeBound.const ((1 : WittCoordinateLift (g + r)) i j)
    · simpa [derivation_to_triples, p] using (GeneratedDegreeBound.const (a := 0) (-1)).mul (GeneratedDegreeBound.exists_complex_lattice_realization (Sum.inr (i, j) : ι ⊕ double_block_equiv (g + r)))
  have h_loc_2138 : ∀ i j, GeneratedDegreeBound 1 fun x => stacked_period_matrix (p x) i j := by
    rintro (i | i) j
    · exact GeneratedDegreeBound.exists_complex_lattice_realization (Sum.inr (i, j) : ι ⊕ double_block_equiv (g + r))
    · exact GeneratedDegreeBound.const ((1 : WittCoordinateLift (g + r)) i j)
  have m1 : ∀ (A : upper_half_plane_relation (g + r) ℂ) i j, GeneratedDegreeBound 1 fun x => (derivation_to_triples (p x) * A) i j := fun A i j =>
    GeneratedDegreeBound.pol_100 fun k => (h_loc_18633 i k).mul (GeneratedDegreeBound.const (a := 0) _)
  have dot_product_singleton_words : ∀ (A : upper_half_plane_relation (g + r) ℂ) i j, GeneratedDegreeBound 1 fun x => (A * stacked_period_matrix (p x)) i j := fun A i j =>
    GeneratedDegreeBound.pol_100 fun k => (GeneratedDegreeBound.const (a := 0) _).mul (h_loc_2138 k j)
  obtain ⟨𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := subspace_bound_of_scalar_bounds (a := 2) (fun x (A : upper_half_plane_relation (g + r) ℂ) => derivation_to_triples (p x) * A * stacked_period_matrix (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => GeneratedDegreeBound.exists_dual_coordinate_expansion fun i j => GeneratedDegreeBound.pol_100 fun k => (m1 A i k).mul (h_loc_2138 k j)) (exists_uniform_bound_of_small_sq_integral 𝔥) (finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) y)
  obtain ⟨h_arg_7898, eva_104, definable_exists_finite_coefficient_data⟩ := subspace_bound_of_scalar_bounds (a := 1) (fun x (A : upper_half_plane_relation (g + r) ℂ) => (derivation_to_triples (p x) * A, A * stacked_period_matrix (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, evr_100, blm_100⟩ := GeneratedDegreeBound.exists_dual_coordinate_expansion (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, def_100, par_102⟩ := GeneratedDegreeBound.exists_dual_coordinate_expansion (dot_product_singleton_words A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le evr_100 def_100), fun x => by
        rw [map_add, blm_100, par_102]; simp [← map_add]⟩) (exists_uniform_bound_of_small_sq_integral 𝔥) (matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) y)
  have tendsto_inv_pow_at_top_zero : finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ h_arg_7898, fun P h => h.elim (fun h => (bracket_quadratic_form_le P h).trans (by omega)) fun h => (eva_104 P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, definable_formula_exists_arrays, definable_exists_finite_coefficient_data]
  exact (((l.admissible_matrix_differential g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem constant_on_ball_of_countable_germ {n : ℕ} {T : ℂ → WittCoordinateLift n} (h : DifferentiablePointGerm (exists_uniform_residue_bound T)) {𝒞 : Set (WittCoordinateLift n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.analytic_at_cone_coordinates h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end is_admissible_matrix.MultivariatePolynomialRelations
