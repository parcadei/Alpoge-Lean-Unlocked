import P.AffineRelationSystem_M29571

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval pderiv)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 InvolutionPreservingRepresentation tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (rational_coefficient_bound block_mem_lie_algebra_iff)

def has_bounded_polynomial_representation {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, WeightedIrreducibilityBounds Y f ∧ ∀ s, aeval (y s) f = h s
namespace has_bounded_polynomial_representation
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : has_bounded_polynomial_representation y Y h) (l : Y ≤ Y') : has_bounded_polynomial_representation y Y' h := let ⟨f, p, e⟩ := a; ⟨f, WeightedIrreducibilityBounds.mono p l, e⟩
theorem congr (a : has_bounded_polynomial_representation y Y h) (l : ∀ s, h s = h' s) : has_bounded_polynomial_representation y Y h' := funext l ▸ a
theorem exists_polynomial_lift_with_support (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : WeightedIrreducibilityBounds Y f) : has_bounded_polynomial_representation y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, zero_free_polydisc_rename p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem exists_complex_lattice_realization (hw : ∃ j, ∀ s, y s j = h s) : has_bounded_polynomial_representation y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : has_bounded_polynomial_representation y Y fun _ => n :=
  ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem is_integral_of_jet_coordinates {n : ℤ} (l : n.natAbs ≤ Y) : has_bounded_polynomial_representation y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem exists_rescaled_parameter_bounds : has_bounded_polynomial_representation y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : has_bounded_polynomial_representation y Y h) (b : has_bounded_polynomial_representation y Y' h') : has_bounded_polynomial_representation y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem fg_adjoin_and_is_transcendence_basis (a : has_bounded_polynomial_representation y Y h) (b : has_bounded_polynomial_representation y Y h') : has_bounded_polynomial_representation y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.fg_adjoin_and_is_transcendence_basis p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem pol_100 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, has_bounded_polynomial_representation y Y (F i)) : has_bounded_polynomial_representation y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.pol_100 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem sq_le_sum_norm_pow_sq (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : rational_coefficient_bound Y f) :
    has_bounded_polynomial_representation y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (exists_polynomial_lift_with_support hw (f := P) (ClosedProjectiveEmbedding.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem has_deriv_at_aeval {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (exists_monic_division_degree_bound (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, coefficient_derivative_c]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, eventually_transform_add_1]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, deriv_mul_eventually, coordinate_vanishes_on_variable, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem addition_formula_derivatives {k : Equ_100} {z v : ι → k} (a : has_bounded_polynomial_representation y Y h) (wed_100 : v ∈ bounded_evaluation_submodule Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := map_monic_division (z := z) (v := v) (algebraMap k ℂ) f
  have frame_residual : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [frame_residual, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := has_deriv_at_aeval (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [wed_100 f p m.1, map_zero]))
end has_bounded_polynomial_representation

theorem affine_value_and_deriv_zero (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem le_refinement_of_linear_bound {a Y : ℕ} (h : ContainsSpecialLinear_1 Y) (l : a ≤ 99 * Y) : a ≤ exists_ring_maps_with_nilpotent_images 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((PolynomialMatrix_4.reduced_gram_coordinate_bound h).trans (PolynomialMatrix_4.refinement_mono_left (a := 1) (by norm_num) Y))

namespace BoundedCoefficientFamily
variable {g r M N : ℕ} {k : Equ_100} {X α ι : Type} [Fintype X] [Fintype α] {D : BoundedCoefficientFamily g r M k X α} {δ : D.field_absolute_value → k} {Δ : WittCoordinateLift (g + r)}
namespace AffineRelationSystem
theorem frame_kernel_card_bound (ok : D.AffineRelationSystem N) : Fintype.card D.field_absolute_value ≤ N ∧ Fintype.card (FiniteRelationWitnesses g M) ≤ N ∧ Fintype.card (analytic_index_space r) ≤ N :=
  have a : Fintype.card D.field_absolute_value ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.field_absolute_value)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.field_absolute_value)) fun _ _ h => by simpa using h).trans a⟩
theorem affine_evaluation_ne_zero (ok : D.AffineRelationSystem N) (c : ConjugatePeriodLattice M D.T) (o : analytic_index_space r) : tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) ≠ 0 :=
  left_ne_zero_of_mul (coefficient_eq_mul_exp ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem coordinate_inl_eq_ratio (ok : D.AffineRelationSystem N) (c : ConjugatePeriodLattice M D.T) (o : analytic_index_space r) (b : FiniteRelationWitnesses g M) :
    (D.x (c, .inl (o, b)) : ℂ) = tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) b (nonpos_of_binary_coordinates D.T o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) := by
  rw [ok.x, adjoin_image_eq_top_of_base_change, Sum.elim_inl, coefficient_eq_mul_exp ok.mem.1, coefficient_eq_mul_exp ok.mem.1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)]
theorem conjugate_coordinate_ne_zero (ok : D.AffineRelationSystem N) (c : ConjugatePeriodLattice M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem characteristic_locus_eq_local_eval (ok : D.AffineRelationSystem N) (t : D.automorphy_factor_submodule δ Δ) (o : analytic_index_space r) (b : FiniteRelationWitnesses g M) :
    (D.characteristic_locus δ (o, b) : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 (nonpos_of_binary_coordinates Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem theta_cross_identity_of_coordinates (ok : D.AffineRelationSystem N) (p q : FiniteRelationWitnesses g M → k) : (fun i => ((augmented_inverse_family D.ζ D.u p q i : k) : ℂ)) =
    augmented_inverse_family (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (D.c₀.1 none) (local_component_lifting D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact map_augmented_inverse_family (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem exists_glued_residue_data (ok : D.AffineRelationSystem N) (t : D.automorphy_factor_submodule δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.extended_coordinate_values i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.characteristic_locus δ p)
    (o : analytic_index_space r) (c b : FiniteRelationWitnesses g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) e (z s) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) c (z s)) :
    ∃ h, has_bounded_polynomial_representation y (3 * N + 1) h ∧ ∀ s, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) c (z s) ≠ 0 → h s = 2 ^ N * deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) c (z s) (nonpos_of_binary_coordinates Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = augmented_inverse_family (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (D.c₀.1 none) (local_component_lifting D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.theta_cross_identity_of_coordinates 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = augmented_inverse_family (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (D.c₀.1 none) (local_component_lifting D.T)) 0
      (fun e => tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) e (z s) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (has_bounded_polynomial_representation.pol_100 Finset.univ fun e => (has_bounded_polynomial_representation.sq_le_sum_norm_pow_sq a' ((ok.sq c).2 b e)).mul (has_bounded_polynomial_representation.exists_complex_lattice_realization (h2 (o, e)))).mono
    (by have := ok.frame_kernel_card_bound.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.tendsto_diagonal_of_uniform c _ (nonpos_of_binary_coordinates Δ o) hs).1 b, ok.characteristic_locus_eq_local_eval t, Finset.mul_sum, mul_assoc]
end AffineRelationSystem
end BoundedCoefficientFamily

theorem finite_polynomial_criterion_2 : absolute_value_comparison_condition_5 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.field_absolute_value → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine mem_span_iff_zero_extension.2 fun f sf pair_eq_code_of_equality => ?_
  let y : ℂ → γ' ⊕ D.field_absolute_value ⊕ D.Φ → ℂ := fun s => Sum.elim (block_mem_lie_algebra_iff κ') (Sum.elim (block_mem_lie_algebra_iff D.x) fun j => D.admissible_weight_valuation_bound_1 δ j + s * φ j)
  have algebraic_relation_of_cofinite_specializations : ∀ a ∈ Set.range κ ∪ Set.range (D.characteristic_locus δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, has_bounded_polynomial_representation y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.exists_glued_residue_data t (fun i => algebraic_relation_of_cofinite_specializations _ (.inl (hκ ⟨i, rfl⟩))) (fun p => algebraic_relation_of_cofinite_specializations _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => nonpos_of_binary_coordinates D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.coordinate_inl_eq_ratio c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.affine_evaluation_ne_zero c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((has_bounded_polynomial_representation.exists_rescaled_parameter_bounds (Y := N)).mul ((has_bounded_polynomial_representation.exists_complex_lattice_realization (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (has_bounded_polynomial_representation.exists_complex_lattice_realization ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.conjugate_coordinate_ne_zero c χ), mul_left_comm _ s]
  have P : ∀ j, has_bounded_polynomial_representation y (Y + Y) fun _ => aeval (block_mem_lie_algebra_iff (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    has_bounded_polynomial_representation.exists_polynomial_lift_with_support (w := fun _ => block_mem_lie_algebra_iff (Sum.elim κ D.x)) (Sum.rec (fun i => algebraic_relation_of_cofinite_specializations _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (ClosedProjectiveEmbedding.mono ((scalar_extension_condition_1.level_subgroup.projection_eq_of_bracket_eq_zero _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.field_absolute_value → k, ∑ j, (v j : ℂ) * aeval (block_mem_lie_algebra_iff (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (exists_monic_division_degree_bound (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(map_monic_division _ f).2, exists_monic_division_degree_bound, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [mem_span_iff_zero_extension.1 hδ f sf pair_eq_code_of_equality, map_zero] at e0
  have K := ((has_bounded_polynomial_representation.pol_100 Finset.univ fun j => (G j).mul (P j)).mono (le_refinement_of_linear_bound (ok.exi_138.mono hN)
    ((Nat.add_le_add_right ok.frame_kernel_card_bound.1 _).trans (by have : 65536 ≤ N := ok.exi_138; omega)))).addition_formula_derivatives (mem_span_iff_zero_extension.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, affine_value_and_deriv_zero _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (exists_monic_division_degree_bound (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((affine_value_and_deriv_zero _ _).1.trans (mul_zero _)) (affine_value_and_deriv_zero _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem real_parameter_condition_1 : absolute_value_height_condition_3 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : local_component_lifting D.T ∈ exi_130 g := ok.mem.2
  have definable_vector_combination : 65536 ≤ N := ok.exi_138
  have h_mem_1919 := ok.frame_kernel_card_bound.2.2
  have z0 : ∀ o, nonpos_of_binary_coordinates D.T o + (0 : ℂ) • nonpos_of_binary_coordinates Δ o = nonpos_of_binary_coordinates D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : ConjugatePeriodLattice M D.T) o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o + (0 : ℂ) • nonpos_of_binary_coordinates Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.affine_evaluation_ne_zero c o
  let y : ℂ → γ ⊕ D.field_absolute_value ⊕ D.Φ → ℂ := fun s => Sum.elim (block_mem_lie_algebra_iff κ) (Sum.elim (fun j => j.2.elim (fun p =>
    tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) p.2 (nonpos_of_binary_coordinates D.T p.1 + s • nonpos_of_binary_coordinates Δ p.1) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (j.1.1 p.1) (nonpos_of_binary_coordinates D.T p.1 + s • nonpos_of_binary_coordinates Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.admissible_weight_valuation_bound_1 δ j + s * φ j)
  have algebraic_relation_of_cofinite_specializations : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, has_bounded_polynomial_representation y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (le_refinement_of_linear_bound ok.exi_138 l)).addition_formula_derivatives (mem_span_iff_zero_extension.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.coordinate_inl_eq_ratio c o b).symm, (has_deriv_at_theta_ratio τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact affine_value_and_deriv_zero _ _
      · exact affine_value_and_deriv_zero _ _)
  have V : ∀ j, has_bounded_polynomial_representation y 1 fun s => D.admissible_weight_valuation_bound_1 δ j + s * φ j := fun j => has_bounded_polynomial_representation.exists_complex_lattice_realization ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ConjugatePeriodLattice M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.exists_glued_residue_data t (fun i => algebraic_relation_of_cofinite_specializations _ (hκ ⟨i, rfl⟩)) (fun p => algebraic_relation_of_cofinite_specializations _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => nonpos_of_binary_coordinates D.T o + s • nonpos_of_binary_coordinates Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have shifted_commutator_sandwich_eq_zero := K ((((has_bounded_polynomial_representation.exists_rescaled_parameter_bounds (Y := N)).mul ((V (c, χ)).fg_adjoin_and_is_transcendence_basis (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).fg_adjoin_and_is_transcendence_basis
      ((has_bounded_polynomial_representation.pol_100 Finset.univ fun o => (has_bounded_polynomial_representation.is_integral_of_jet_coordinates ((ok.e χ).2 o)).mul
        ((has_bounded_polynomial_representation.exists_complex_lattice_realization (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.admissible_weight_valuation_bound_1 δ (c, χ) + s * φ (c, χ) - (D.admissible_weight_valuation_bound_1 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (analytic_line_restriction M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) s - analytic_line_restriction M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) s)))
      ((eventually_all.2 fun o => (eventually_ne_of_injective_fderiv τ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero D.c₀ o)).and (eventually_ne_of_injective_fderiv τ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← line_difference_eq_scaled_derivative τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, galois_double_theta_translate, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((affine_value_and_deriv_zero _ _).2.fun_sub (affine_value_and_deriv_zero _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((has_deriv_at_line_restriction τ _ _ (n0 c o)).fun_sub (has_deriv_at_line_restriction τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have mul_106 := (mul_eq_zero.1 shifted_commutator_sandwich_eq_zero).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at mul_106
    rw [hψ, hψ]
    linear_combination mul_106
  obtain ⟨n, m, b, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := ok.cons
  have com_124 : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans h_mem_1919)
  have lin : ∀ χ (u : analytic_index_space r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, polynomial_bound_by_sixth_power, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have shifted_commutator_sandwich_eq_zero := K ((((has_bounded_polynomial_representation.is_integral_of_jet_coordinates power_growth_estimate_of_le_pow).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).fg_adjoin_and_is_transcendence_basis
      ((has_bounded_polynomial_representation.pol_100 m fun μ => (has_bounded_polynomial_representation.is_integral_of_jet_coordinates ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((affine_value_and_deriv_zero _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (affine_value_and_deriv_zero _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 shifted_commutator_sandwich_eq_zero]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_with_coordinates (fun o : analytic_index_space r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * eventually_bounded_family_relation_of_mem_adjoin S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.gaussian_twist_jet δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (c'.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) - valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (D.c₀.1 none) 0 (nonpos_of_binary_coordinates Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.tendsto_diagonal_of_uniform _ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero c' o)).2, ← funext (ok.characteristic_locus_eq_local_eval t o), ← funext (ok.coordinate_inl_eq_ratio c' o),
      ← ok.theta_cross_identity_of_coordinates, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end differentiable_function_integral_estimate.rational_matrix_bound
