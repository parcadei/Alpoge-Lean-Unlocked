import P.ValuationPowDegreeLeOfTotalDegreeLe_M11062

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData)
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {C : D'.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {x : T.X} {g g' : T.G} {γ γ' : matrix_transformation_group D'.n}

theorem intertwining_mul (h : α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α) (h' : α * o.mat g' = pairing_condition_of_abs_det_le γ'.1 * α) : α * o.mat (g * g') = pairing_condition_of_abs_det_le (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, coordinate_map_mul_vec, Matrix.mul_assoc]
theorem unit_relations_iff_algebraic_independent : α * o.mat 1 = pairing_condition_of_abs_det_le (1 : matrix_transformation_group D'.n).1 * α := by rw [map_one, Matrix.mul_one, show pairing_condition_of_abs_det_le _ = 1 from matrix_lift_one, Matrix.one_mul]
theorem anticommutation_inv (h : α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α) : α * o.mat g⁻¹ = pairing_condition_of_abs_det_le γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (lift_mul_inv_and_inv_mul γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem intertwining_pow (h : α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = pairing_condition_of_abs_det_le (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using unit_relations_iff_algebraic_independent
  | succ e a => simpa only [pow_succ] using intertwining_mul a h
theorem exists_smul_projective_repr (t : ℂˣ) (x : T.X) : field_range_le_of_ratios_generate o α (t • x) = field_range_le_of_ratios_generate o α x := congrArg (trdeg_of_independent_coordinate_polynomials α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem coordinate_smul_equivariant {E : IsHypersurfacePresentation} {β : InvolutionPreservingRepresentation E.n D.n ℚ} {δ : InvolutionPreservingRepresentation E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : field_range_le_of_ratios_generate o β (g • x) = trdeg_of_independent_coordinate_polynomials δ (field_range_le_of_ratios_generate o α x) := by
  rw [field_range_le_of_ratios_generate, field_range_le_of_ratios_generate, o.eqv, ← action_iff_mul_action, ← action_iff_mul_action, h]
theorem eval_smul_action (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.eval_smul_transform g (m.z i) x, m.mem_subgroup_space_of_mem_top i g a]
theorem scalar_eq_one_of_eval_eq {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.ne_zero_of_order_eq_one x; Units.ext ((mul_eq_right₀ n).1 ((eval_chart_coordinate t x i).symm.trans (h i)))
theorem smul_lift_and_cartier_image {V : ValuationSubring ℂ} (r : m.cartier_image_condition Alg_100 x) {t : ℂˣ} (h : m.WittCoordinateLift V (t • x)) : ∃ s : ℂˣ, m.WittCoordinateLift V (s • x) ∧ m.cartier_image_condition Alg_100 (s • x) := by
  obtain ⟨c, k, u⟩ := (witt_coordinate_lift_iff.1 h).2
  obtain ⟨i, q⟩ := ultrametric_theta_torsion_criterion k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.exists_adjoin_coeffs_of_valuation_cover (by simp [e]), fun j => ?_⟩
  simpa [eval_chart_coordinate, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem exists_nonzero_maximal_coordinate {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, homogeneous_relation_matrix⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using homogeneous_relation_matrix i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (homogeneous_relation_matrix l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def tendsto_of_flat_valuation_transfer (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def exists_bounded_conjugate_cocharacter (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (tendsto_of_flat_valuation_transfer e l j)) * m.z (tendsto_of_flat_valuation_transfer e j j) ^ (r - A.card)
theorem cocharacter_ideal_tuple_condition (A : Finset (Fin r)) (j : Fin r) : T.ideal_tuple_condition r (exists_bounded_conjugate_cocharacter e A j) := fun s x => by
  simp only [exists_bounded_conjugate_cocharacter, map_mul, map_prod, map_pow, eval_chart_coordinate, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem eval_eq_theta_product_ratio (i) : T.ev x (m.z i) = T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, tendsto_of_flat_valuation_transfer, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem evaluation_ne_zero : T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.ne_zero_of_order_eq_one x; k (by rw [eval_eq_theta_product_ratio h n, z, zero_mul])
theorem gauge_eq_exp_sq_dist (l l') : T.ev x (m.z (tendsto_of_flat_valuation_transfer e l l')) = T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [eval_eq_theta_product_ratio h n]
  simp only [tendsto_of_flat_valuation_transfer, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem theta_ratio_product_eq (A : Finset (Fin r)) (l) : T.ev x (exists_bounded_conjugate_cocharacter e A l) =
    T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [exists_bounded_conjugate_cocharacter, map_mul, map_prod, map_pow, gauge_eq_exp_sq_dist h n l, Finset.prod_congr rfl fun k _ => gauge_eq_exp_sq_dist h n k l]
  generalize T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem valuation_bound_of_transcendental_ratio {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)))) ∧
      ∀ A l, N (T.ev x (exists_bounded_conjugate_cocharacter e A l)) ≤ N (T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [eval_eq_theta_product_ratio h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [theta_ratio_product_eq h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem valuation_comparison_iff_unit_ratios (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (valuation_bound_of_transcendental_ratio h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [eval_eq_theta_product_ratio h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (evaluation_ne_zero h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem polynomial_valuation_principle_holds : polynomial_valuation_principle_2 := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, evr_100, blm_100⟩ := exists_inverse_pullback h
  obtain ⟨a, e, v, cd, ch⟩ := is.exists_veronese_factorization
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (field_range_le_of_ratios_generate o α x) (e i j) := v
  have mem : ∀ x, field_range_le_of_ratios_generate o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (exists_smul_projective_repr s x).symm⟩, fun p w => exists_maximal_valuation_coordinate_1.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => coordinate_smul_equivariant k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : field_range_le_of_ratios_generate o α x = y := (congrArg _ q).trans ((action_iff_mul_action α β y).symm.trans (by rw [blm_100, trace_one_ne_zero_of_finite_extension]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (evaluation_ne_zero (v x) n))⁻¹ • x, exists_smul_projective_repr _ _, fun r i => ?_⟩
    rw [eval_chart_coordinate, eval_eq_theta_product_ratio (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (evaluation_ne_zero (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (tendsto_of_flat_valuation_transfer e l j)) (r (tendsto_of_flat_valuation_transfer e l' j)))
    rwa [gauge_eq_exp_sq_dist (v x) n l, gauge_eq_exp_sq_dist (v x) n l', mul_div_mul_left _ _ (evaluation_ne_zero (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [field_range_le_of_ratios_generate, ← action_iff_mul_action, evr_100, trace_one_ne_zero_of_finite_extension] using congrArg (trdeg_of_independent_coordinate_polynomials β) q
  · obtain ⟨j, n, u⟩ := exists_nonzero_maximal_coordinate w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (valuation_comparison_iff_unit_ratios (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (tendsto_of_flat_valuation_transfer e l j) 1 + .single (tendsto_of_flat_valuation_transfer e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨tendsto_of_flat_valuation_transfer e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [tendsto_of_flat_valuation_transfer]⟩⟩, fun i s =>
        (valuation_comparison_iff_unit_ratios (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (field_range_le_of_ratios_generate o α x) l / C.θ 3 (field_range_le_of_ratios_generate o α x) j) = 1 ∧ i = tendsto_of_flat_valuation_transfer e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [tendsto_of_flat_valuation_transfer, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (weighted_pullback_comp (weighted_pullback_comp h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, blm_100, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.norm_kronecker_eq_mul N, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, intertwining_mul b d⟩⟩,
      1, one_mem _, unit_relations_iff_algebraic_independent⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, anticommutation_inv b⟩⟩
    obtain ⟨M, m1, -, dot_product_singleton_words⟩ := (commute_local_parameter_pow D D' α (ordered_family_iso_of_weighted_pullback h)).2 N p
    have l : m.Ari_100 A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (dot_product_singleton_words γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.norm_kronecker_eq_mul g).2 ⟨γ, generated_le_of_subset t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.norm_kronecker_eq_mul g).1 g.2
        ⟨_, determinant_fiber_bound_1 (mul_mem (mul_mem c (generated_le_of_subset t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using period_lattice_conjugate δ.mul_inv (exists_entry_sub_one_eq_mul a)), intertwining_mul (intertwining_mul f b) (anticommutation_inv f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al exists_monic_division_degree_bound => ?_⟩
    obtain ⟨G, _, _, -, κ, exists_injective_matrix_extension, shifted_commutator_sandwich_eq_zero, cd, -⟩ := l.exists_ring_model_of_galois_rat_func ⊤
    haveI := Fact.mk hq
    obtain ⟨s, h_loc_1047⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ exists_monic_division_degree_bound)
    obtain ⟨g, rfl⟩ := exists_injective_matrix_extension s
    obtain ⟨γ, c, f⟩ := (is.norm_kronecker_eq_mul g).1 g.2
    obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := valuation_pow_degree_le_of_total_degree_le hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ conjugate_period_lattice_refl)
    exact n1 (h_loc_1047 ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((shifted_commutator_sandwich_eq_zero _).2 ⟨_, determinant_fiber_bound_1 (pow_mem c n) power_growth_estimate_of_le_pow, intertwining_pow f n⟩)))

theorem polynomial_valuation_condition_holds_6 : kernel_vector_polynomial_valuation_condition_1 := by
  intro T D D' o α C m h is
  obtain ⟨evr_100, blm_100, -⟩ := polynomial_valuation_principle_holds T D D' o α C m h is
  obtain ⟨ζ, norm_sub_real_le_one_add_im, mk⟩ := is.compatible_correspondences_of_level
  refine ⟨ζ, norm_sub_real_le_one_add_im, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have adjoint_conjugate_bracket_coordinates : ∀ {x x'}, T.orbit_approximation σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.mem_subgroup_space_of_mem_top i g (l.le a), finite_of_separating_valuations]
  have key : ∀ x x' v, C.GaloisLevelCompatibility σ (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') v → ConjugatePeriodLattice (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.orbit_approximation σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (conjugate_period_lattice_trans b (is_symm_congr c))
    simpa [scalar_eq_one_of_eval_eq fun i => (adjoint_conjugate_bracket_coordinates q i).trans (e i).symm] using q
  refine ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, fun f r g a => eq_of_agree_on_eigenvectors fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := exists_conjugate_orbit_preimage local_matrix_mul_vec_mem (T := graded_matrix_ring C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (blm_100 x').1
  obtain ⟨x, rfl, -⟩ := evr_100 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.norm_kronecker_eq_mul _).1 (inv_mem a)
  have map_zeta_ratio_inv_action : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [eval_chart_coordinate, ← adjoint_conjugate_bracket_coordinates q i]
  rw [← exists_smul_projective_repr (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (conjugate_period_lattice_trans e c) map_zeta_ratio_inv_action _ (m.sum_smul_div_pow_mem.1 (l.trace_span_of_paired_scalars ⊤ a (mem_top_algebra r))).1, eval_action, eval_action]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (period_lattice_conjugate γ.mul_inv (conjugate_period_lattice_trans e c)) (fun i => by rw [eval_smul_action (inv_mem a), eval_smul_action (inv_mem a), map_zeta_ratio_inv_action]) f r).symm
  rw [coordinate_smul_equivariant w, coordinate_smul_equivariant w, matrix_action_eq_arithmetic_action, matrix_action_eq_arithmetic_action]
  exact galois_level_compatibility_left_mul ((local_matrix_mul_vec_mem _ (graded_matrix_ring C) _ _ _ _ n).2.2.1 γ t).2 t

theorem norm_eval_le_max_coordinate (m : T.PadicComplexRealization) {f : T.R} (d : T.ideal_tuple_condition 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin Alg_100 (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.ne_zero_of_order_eq_one x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.ideal_tuple_condition 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.map_zeta_ratio_inv_action j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem val_151 (D : IsHypersurfacePresentation) : ∃ d, WeightedPullbackData D D d 1 := by simpa only [show pairing_condition_of_abs_det_le (1 : matrix_transformation_group D.n).1 = 1 from matrix_lift_one] using exists_weighted_pullback_2 (one_mem (D.norm_kronecker_eq_mul 3))
theorem tower_1 (differential_system_pairing : simultaneous_projective_realization) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) : ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := differential_system_pairing D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨val_151 D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem theta_height_of_normalized_coordinates {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : complex_coordinate_condition D.n ℝ} (h : SiegelGeometry.HomogeneousEliminationData (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.theta_family_height D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.theta_family_height, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem finite_matrix_bound_of_lie_height : multivariate_valuation_of_matrix_hypotheses := by
  intro dep fin differential_system_pairing eventually_mem_span_over_subring exists_uniform_lattice_bound_1 exists_integral_commutator_expansion D C
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing C
  obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is
  obtain ⟨a, e, v, -⟩ := is.exists_veronese_factorization
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (field_range_le_of_ratios_generate o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => exists_weighted_pullback_of_ordered_iso ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => def_100 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_eval_le_max_coordinate m (ideal_tuple_condition_action (g := g t.1) (m.map_zeta_ratio_inv_action t.2))
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ frame_residual)
  obtain ⟨A₀, a0, -⟩ := B.model.exists_bounded_eliminant_of_invariant_family _ frame_residual
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => exists_uniform_lattice_bound_1 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (exists_bounded_conjugate_cocharacter e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using total_degree_mul_le_of_add_le (cocharacter_ideal_tuple_condition e t.1 t.2) (total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action (tendsto_of_flat_valuation_transfer e t.2 t.2)) (C.r 3)))
    (fun i => total_degree_pow_le_of_mul_le (ideal_tuple_condition_action (cocharacter_ideal_tuple_condition _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (blm_100 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_nonzero_maximal_coordinate nnnormHom (B.model.ne _ (blm_100 x).1)
      obtain ⟨j', n', u'⟩ := exists_nonzero_maximal_coordinate nnnormHom (B.model.ne _ (blm_100 (g i • x)).1)
      obtain ⟨A, k', homogeneous_relation_matrix⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) l / C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [theta_height_of_normalized_coordinates _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (theta_height_of_normalized_coordinates _ ((B.sep _ (blm_100 (g i • x)).1 _ (k.1.2.2.2 _ (blm_100 x).1)).2
        ⟨δ, dl, (action_iff_mul_action _ _ _).trans (by rw [par_102 _ _ x (hg i)]; exact matrix_action_eq_arithmetic_action _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ homogeneous_relation_matrix) 2))
      have exists_square_decomposition_of_quartic := (c2 (i, tendsto_of_flat_valuation_transfer e j j) (g i • x) _ (valuation_bound_of_transcendental_ratio (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have exi_119 : ‖T.ev x (exists_bounded_conjugate_cocharacter e t.1 t.2)‖ ≤ ‖T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (field_range_le_of_ratios_generate o 1 x) k / C.θ 3 (field_range_le_of_ratios_generate o 1 x) j‖ := by
        exact_mod_cast (valuation_bound_of_transcendental_ratio (v x) n nnnormHom u).2 t.1 t.2
      have exists_affine_fourth_power_repr : ‖_‖ ≤ ‖T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j))‖ := (valuation_bound_of_transcendental_ratio (v x) n nnnormHom u).1 (tendsto_of_flat_valuation_transfer e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.eval_smul_transform] at exists_square_decomposition_of_quartic
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, eval_action, inv_inv, theta_ratio_product_eq (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (exi_119.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) exists_square_decomposition_of_quartic _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (exists_affine_fourth_power_repr.trans exists_square_decomposition_of_quartic) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, valuation_prime_mono (valuation_property_and (eventual_valuation_forall_1 key) (eventual_valuation_forall_1 fun i => (eventually_mem_span_over_subring T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, map_zeta_ratio_inv_action⟩ : ∃ x, field_range_le_of_ratios_generate o 1 x = y ∧ T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := evr_100 y hy
    exact ⟨(Units.mk0 _ (evaluation_ne_zero (v x) n))⁻¹ • x, exists_smul_projective_repr _ _, by simp [eval_chart_coordinate, evaluation_ne_zero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_nonzero_maximal_coordinate V.valuation.toMonoidWithZeroHom (B.model.ne _ (blm_100 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) l / C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) j', weighted_pullback_of_dvd (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← par_102 _ _ x (hg i), ← (blm_100 _).2.2.2, ← (blm_100 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.adjoint_commutator_estimate _ _ _ ▸ t)⟩⟩
  have mixed_monomial_coordinate := (V.valuation_le_one_iff _).2 (eval_mem_of_generators_mem (fun i => by rw [eval_eq_theta_product_ratio (v x) n, map_zeta_ratio_inv_action, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (tendsto_of_flat_valuation_transfer e j' j')))).1 (by rw [action_inv_apply]; exact m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart V _))))
  rw [eval_action, inv_inv] at mixed_monomial_coordinate
  rw [map_mul, map_pow, theta_ratio_product_eq (v x) n, map_zeta_ratio_inv_action, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, eval_action, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((valuation_bound_of_transcendental_ratio (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' mixed_monomial_coordinate _))) 2)

end finite_scale_index.admissible_weight
