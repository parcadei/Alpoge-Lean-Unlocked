import P.MemOfCoordinateExtension_M95504

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finite_family_element
open Matrix Complex finite_scale_index.IsHypersurfacePresentation
open MvPolynomial (eval X C)
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound)

variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {u ξ η Δ q : complex_coordinate_condition D.n ℂ} {c : transform_compatible D.n ℂ}

theorem weight_inequality_of_eventual_comparison (hx : x ∈ D.X) (h : DifferentialHeightData x (-I) η) (a : N.ProductFieldAutomorphism D (D.e2 η)) (t : D.PeriodUniformization η x y) :
    (∀ u, DifferentialHeightData y I u → DifferentialHeightData x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨ist_101, ite_101⟩ := e_neg_mul_of_eigenvector hx h
  have n1 := t.2 ▸ differential_height_matrix_apply t.1 (block_mem_lie_algebra_iff y - D.e2 η *ᵥ block_mem_lie_algebra_iff x)
  have e : D.e2 η * D.complex_structure_intertwine x = (D.complex_structure_intertwine y - ad D.L ℂ (block_mem_lie_algebra_iff y - D.e2 η *ᵥ block_mem_lie_algebra_iff x)) * D.e2 η := by
    rw [ad_sub_1, complex_structure_intertwine, complex_structure_intertwine, sub_sub_cancel, a.2]
  generalize block_mem_lie_algebra_iff y - D.e2 η *ᵥ block_mem_lie_algebra_iff x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at ist_101 ite_101 e ⊢
  have power_growth_estimate_of_le_pow : ∀ u, DifferentialHeightData y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.exists_integral_commutator_expansion w).exists_bounded_local_ideal_expansion t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [DifferentialHeightData, mulVec_mulVec, ← one_mul (D.complex_structure_intertwine x), ← ist_101, mul_assoc g', e, mul_assoc, mul_assoc, ite_101, mul_one, ← mulVec_mulVec,
      sub_mulVec, power_growth_estimate_of_le_pow u w, sub_zero, w, mulVec_smul]
  · have polynomial_bound_by_sixth_power : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.exi_101 y := by
      have s := n1.shift
      have s2 : D.complex_structure_intertwine y * (ad D.L ℂ m * D.complex_structure_intertwine y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.complex_structure_intertwine y) s)
      simp only [IsHypersurfacePresentation.pm, exi_101, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.exi_101 y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, power_growth_estimate_of_le_pow _ (differential_height_matrix_apply t.1 u), zero_mulVec]] at polynomial_bound_by_sixth_power
    have eight_mul_sq_le_add_three_cube : D.pm y * g * D.complex_structure_intertwine x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, polynomial_bound_by_sixth_power, sub_zero, (annihilator_eigenvalue_imaginary t.1).2.1, smul_mul_assoc]
    have mixed_sum_le_cube : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at eight_mul_sq_le_add_three_cube
      simp only [IsHypersurfacePresentation.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, eight_mul_sq_le_add_three_cube, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← ite_101, ← mul_assoc, ← mixed_sum_le_cube, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def configuration_permutation_subgroup (x : complex_coordinate_condition D.n ℝ) (c : transform_compatible D.n ℂ) (q η : complex_coordinate_condition D.n ℂ) : complex_coordinate_condition D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (block_mem_lie_algebra_iff x - q + I • η)))

theorem top (h : DifferentialHeightData x (-I) η) (t : D.PeriodUniformization η x y) (h1 : c * D.complex_structure_intertwine y = D.complex_structure_intertwine y * c) (h2 : c *ᵥ (block_mem_lie_algebra_iff y - q) = 0) :
    DifferentialHeightData y I (c *ᵥ (block_mem_lie_algebra_iff x - q + I • η)) := by
  have n1 := t.2 ▸ differential_height_matrix_apply t.1 (block_mem_lie_algebra_iff y - D.e2 η *ᵥ block_mem_lie_algebra_iff x)
  rw [show block_mem_lie_algebra_iff x - q + I • η = block_mem_lie_algebra_iff y - q - (block_mem_lie_algebra_iff y - D.e2 η *ᵥ block_mem_lie_algebra_iff x) by rw [exponential_mul_base_point h]; abel, mulVec_sub c (block_mem_lie_algebra_iff y - q), h2,
    zero_sub]
  refine DifferentialHeightData.exi_106 ?_
  rw [DifferentialHeightData, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem linear_term_eq_zero_of_deriv_eq_zero {n : ℕ} {f : ℂ → complex_coordinate_condition n ℂ} (a b c d : complex_coordinate_condition n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem aev_100 (hx : x ∈ D.X) (h : DifferentialHeightData x (-I) η) (a : N.ProductFieldAutomorphism D (D.e2 η)) (t : D.PeriodUniformization η x y) (h1 : c * D.complex_structure_intertwine y = D.complex_structure_intertwine y * c)
    (h2 : c *ᵥ (block_mem_lie_algebra_iff y - q) = 0) (hΔ : DifferentialHeightData x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => configuration_permutation_subgroup x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := weight_inequality_of_eventual_comparison hx h a t
  have m1 := (hΔ.exists_integral_commutator_expansion (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, configuration_permutation_subgroup x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (block_mem_lie_algebra_iff x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [configuration_permutation_subgroup, neg_add_rev, ← neg_smul, exponential_add_of_fixed hx (hΔ.smul _) h.exi_106, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (block_mem_lie_algebra_iff x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := linear_term_eq_zero_of_deriv_eq_zero (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [quadratic_exp_mul_vec, ad_smul_of_comm_ring, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → complex_coordinate_condition n ℂ}
def local_section_family_1 (f : (σ → ℂ) → complex_coordinate_condition n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem local_section_family_1.const (a : complex_coordinate_condition n ℂ) : local_section_family_1 fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem local_section_family_1.exists_complex_lattice_realization (e : Fin n → σ) : local_section_family_1 fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem local_section_family_1.add (h : local_section_family_1 f) (h' : local_section_family_1 g) : local_section_family_1 fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem local_section_family_1.fg_adjoin_and_is_transcendence_basis (h : local_section_family_1 f) (h' : local_section_family_1 g) : local_section_family_1 fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem local_section_family_1.smul (h : local_section_family_1 f) (c : ℂ) : local_section_family_1 fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem local_section_family_1.mul {M : (σ → ℂ) → transform_compatible n ℂ} (h : ∀ i, local_section_family_1 fun z => M z i) (h' : local_section_family_1 f) : local_section_family_1 fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem local_section_family_1.ad (L : IntegralLieBracket n) (h : local_section_family_1 f) (i : Fin n) : local_section_family_1 fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [finite_scale_index.ad, b, Matrix.sum_apply]⟩
end

theorem local_section_matrix_action {σ : Type} {M : (σ → ℂ) → transform_compatible D.n ℂ} {f : (σ → ℂ) → complex_coordinate_condition D.n ℂ} (x : complex_coordinate_condition D.n ℝ) (q : complex_coordinate_condition D.n ℂ)
    (h : ∀ i, local_section_family_1 fun z => M z i) (h' : local_section_family_1 f) : local_section_family_1 fun z => configuration_permutation_subgroup x (M z) q (f z) := by
  have a := local_section_family_1.mul h ((local_section_family_1.const (block_mem_lie_algebra_iff x - q)).add (h'.smul I))
  have b := ((local_section_family_1.const 0).fg_adjoin_and_is_transcendence_basis h').ad D.L
  simp only [zero_sub] at b
  simp only [configuration_permutation_subgroup, quadratic_exp_mul_vec]
  exact local_section_family_1.mul (fun _ => .const _) ((a.add (local_section_family_1.mul b a)).add ((local_section_family_1.mul b (local_section_family_1.mul b a)).smul _))

theorem exists_chart_for_parameter_fiber (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    DifferentialHeightData x (-I) (D.co x y) ∧ N.ProductFieldAutomorphism D (D.e2 (D.co x y)) ∧ D.PeriodUniformization (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ projection_mem_negative_imaginary_eigenspace hx _, (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem affine_height_le_of_pullback_vanishes (ta : SiegelGeometry.complex_family_growth_of_derivative_test) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) : F.adjoint_mem_and_neg_eigenvalue := by
  intro D U U' N v y w hy hw rk wei_121 wed_100 hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have exi_122 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := count_le_succ_height_mul_pi D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse x0 (hy.2.1 t ht)
  have c1 := fun t ht => cast_matrix_commutes_complex_structure (N := N') weighted_projectors_mul_inverse (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((polynomial_continuity_2 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, exists_computable_bound N' (v'.map Int.cast) *ᵥ (block_mem_lie_algebra_iff (y t) - block_mem_lie_algebra_iff (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (cast_matrix_annihilates_block hv' hU' (h t ht).1.2)
  have complex_coordinate_components := local_section_family_1.exists_complex_lattice_realization (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose inverse_matrix_relations e0 using (local_section_family_1.mul (fun i => .const (D.pm D.y₀ i)) complex_coordinate_components).fg_adjoin_and_is_transcendence_basis complex_coordinate_components
  choose decode_assignment e1 using local_section_matrix_action (M := fun z => exists_computable_bound N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (local_section_family_1.const _).fg_adjoin_and_is_transcendence_basis (local_section_family_1.exists_complex_lattice_realization fun j => Sum.inl (i, j))) complex_coordinate_components
  choose E2 e2 using local_section_matrix_action (M := fun _ => exists_computable_bound N' (v'.map Int.cast)) D.y₀ (block_mem_lie_algebra_iff (y 0)) (fun _ => .const _) complex_coordinate_components
  obtain ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1⟩ : ∃ W : Submodule ℂ (complex_coordinate_condition D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← singleton_height_bound_iff]
  refine ta _ _ _ 1 (exists_uniform_residue_bound w) _ (Sum.elim inverse_matrix_relations (Sum.elim decode_assignment E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := c t ht
      have scaled_product_le_scaled_sq := congrArg (· *ᵥ block_mem_lie_algebra_iff D.y₀) (((((weighted_projectors_mul_inverse D).2.2 _ x0).2.2.2 _ _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2.2 (w t)).1 (h t ht).2).1
      have connected_invariant_open_comparison := (differential_height_at_zero D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, connected_invariant_open_comparison, sub_zero, zero_mulVec,
        inv_eq_left_inv (e_neg_mul_of_eigenvector x0 shifted_commutator_sandwich_eq_zero).1] at scaled_product_le_scaled_sq
      refine (e1 i _).trans (congrFun (show configuration_permutation_subgroup D.y₀ (exists_computable_bound N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [configuration_permutation_subgroup, sub_zero, ← exponential_mul_base_point shifted_commutator_sandwich_eq_zero, exists_computable_bound, sub_mulVec, mulVec_sub, mulVec_sub, scaled_product_le_scaled_sq, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (block_mem_lie_algebra_iff D.y₀), (e_neg_mul_of_eigenvector x0 shifted_commutator_sandwich_eq_zero).1, one_mulVec, mulVec_smul, connected_invariant_open_comparison, smul_zero]
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := c t ht
      exact (e2 i _).trans (congrFun (((weight_inequality_of_eventual_comparison x0 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 _ (top shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := c 0 exi_122
  have d0 := sub_eq_zero.1 (linear_term_eq_zero_of_deriv_eq_zero (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : DifferentialHeightData D.y₀ (-I) Δ := d0 ▸ projection_mem_negative_imaginary_eigenspace x0 Δ
  refine polynomial_differentiation_condition_1 Δ d0 ⟨⟨mem_subspace_of_annihilated hv' (aev_100 x0 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (c1 0 exi_122) (c2 0 exi_122) d1 fun i => ?_), _, rfl⟩, mem_subspace_of_annihilated wed_100 (aev_100 (q := 0) x0 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    (cast_matrix_commutes_complex_structure weighted_projectors_mul_inverse hU.1 (wei_121 ▸ (h 0 exi_122).2)) (by rw [sub_zero]; exact cast_matrix_annihilates_block wed_100 (small_range_sequence_spec hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← wei_121]
    exact this

end finite_scale_index.finite_family_element
