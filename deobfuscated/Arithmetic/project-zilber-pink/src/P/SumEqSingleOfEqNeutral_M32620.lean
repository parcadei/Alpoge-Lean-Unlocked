import P.SquareCornerBounds_M28939
import P.ArithmeticImageAnalyticLocus_M78784
import P.AdjoinGeneratorComparison_M84995

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.subfield_descent
open SiegelGeometry Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem projective_image_reindex {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.ProjectiveImageCriterion X θ 𝒯) (e : κ' ≃ κ) :
    ∃ h_arg_14064, F.ProjectiveImageCriterion X (fun p i => θ p (e i)) h_arg_14064 := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.exists_bounded_eliminant_of_invariant_family τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, eval_sum_smul_basis⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun eval_sum_smul_basis (e i)⟩
theorem sum_eq_single_of_eq_neutral {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open is_admissible_matrix in
theorem etale_matrix_lifting (core_condition_22 : analytic_continuity_condition_1) {g r M : ℕ} {𝒯 h_arg_14064} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (dyadic_quadratic_valuation_bound : F.ProjectiveImageCriterion (theta_coordinate_value_pow_four_transform g r) (co M) h_arg_14064) :
    ∃ (D : dist_le_of_observable_family_close g r M ⊥) (e : Fin D.n ≃ is_admissible_complex_matrix g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (is_admissible_complex_matrix g r M)).symm
  have s0 : ∀ S ∈ (⊥ : is_admissible_matrix.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : is_admissible_complex_matrix g r M → ℂ, compare_compatible_matrix_images (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [compare_compatible_matrix_images]
  obtain ⟨h_arg_1246, m₁⟩ := projective_image_reindex dyadic_quadratic_valuation_bound e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, h_arg_1246, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((core_condition_22 g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := combine_algebra_blocks.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [idempotent_glue_mul]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [extend_matrix_subspace] using h
      obtain ⟨s, s0, h⟩ := ((combine_algebra_blocks.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [idempotent_glue_mul] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := sum_eq_single_of_eq_neutral _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def exists_witt_fraction_height_data {g r : ℕ} (i : power_series_order_ideal (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((is_admissible_matrix.spe_100 g r).symm i)
open is_admissible_matrix in
theorem scaled_transpose_mul_entry {g r : ℕ} (t c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) (i j : power_series_order_ideal (g + r)) :
    bounded_aeval_of_common_denominator c a (v * (t • 1 : IteratedIdealBounds r ℚ)) ((t • 1 : IteratedIdealBounds r ℚ)ᵀ * S * (t • 1 : IteratedIdealBounds r ℚ)) i j = t ^ (exists_witt_fraction_height_data j - exists_witt_fraction_height_data i) * bounded_aeval_of_common_denominator c a v S i j := by
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  simp only [bounded_aeval_of_common_denominator, period_coordinate_list.specialize_block_matrix, exists_witt_fraction_height_data, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open is_admissible_matrix in
theorem bounded_integral_matrix_representatives (m1 : block_coordinate_linearity_and_recovery) (pu : annihilator_analytic_continuation) {g r : ℕ} {N ω : ℕ} (is_compatible_lie_extension : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, rational_block_condition A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : upper_half_plane_relation (g + r) ℤ, B = exists_derivation_over_algebraic_extension Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ exi_101 ((N : ℚ) • 1 : IteratedIdealBounds r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ exi_101 ((N : ℚ) • 1 : IteratedIdealBounds r ℚ) 𝔥 ∧
      ∃ Z : upper_half_plane_relation (g + r) ℤ, B = exists_derivation_over_algebraic_extension Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (exists_witt_fraction_height_data j - exists_witt_fraction_height_data i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, bounded_aeval_of_common_denominator c a (v * ((N : ℚ) • 1 : IteratedIdealBounds r ℚ)) (((N : ℚ) • 1 : IteratedIdealBounds r ℚ)ᵀ * S * ((N : ℚ) • 1 : IteratedIdealBounds r ℚ)) =
    Φ (bounded_aeval_of_common_denominator c a v S) := fun c a v S => Matrix.ext (scaled_transpose_mul_entry _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (period_coordinate_list.theta_elimination_iff m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (exists_witt_fraction_height_data j - exists_witt_fraction_height_data i) * Z i j, by ext; simp [Φ, map_zeta_ratio_inv_action, exists_derivation_over_algebraic_extension], fun i j => ?_⟩
  have : exists_witt_fraction_height_data j ≤ 2 := by unfold exists_witt_fraction_height_data; rcases (spe_100 g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast is_compatible_lie_extension) (by omega)) (determinant_product_equations_of_fintype i j) (abs_nonneg _) (by positivity)
end differentiable_function_integral_estimate.subfield_descent
