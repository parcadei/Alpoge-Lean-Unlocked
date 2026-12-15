import P.SmoothContinuityCondition_M80590

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace finite_scale_index.N.RootSubspaces
open Filter Topology
variable {n : ℕ}

def projective_line_zero_count (z : complex_coordinate_condition n ℤ) : complex_coordinate_condition n ℝ := cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)
theorem mem_real_span_of_rational_duals {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℚ} (h : x ∈ U) : cartier_operator_of_perfect_field x ∈ derivation_residue_set U := Submodule.subset_span ⟨x, h, rfl⟩
theorem mul_vec_mem_of_generators {U U' : RootCorootAxioms n} (h : U ≤ U') : derivation_residue_set U ≤ derivation_residue_set U' := Submodule.span_mono (Set.image_mono h)
theorem perfect_field_map_add (x y : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (x + y) = cartier_operator_of_perfect_field x + cartier_operator_of_perfect_field y := funext fun _ => Rat.cast_add _ _
theorem real_coordinate_scaling (t : ℚ) (x : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (t • x) = (t : ℝ) • cartier_operator_of_perfect_field x := funext fun _ => Rat.cast_mul _ _

theorem exists_linear_map_of_period_uniformization {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℝ} (h : x ∈ derivation_residue_set U) {O : Set (complex_coordinate_condition n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • projective_line_zero_count z ∈ O := by
  have : x ∈ closure (cartier_operator_of_perfect_field '' (U : Set (complex_coordinate_condition n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, perfect_field_map_add p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, real_coordinate_scaling p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [projective_line_zero_count, e, real_coordinate_scaling, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem map_coefficients_of_algebra_compatibility {W : Submodule ℝ (complex_coordinate_condition n ℝ)} {z u : complex_coordinate_condition n ℝ} {φ : complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem exists_monomial_expansion_2 {W : Submodule ℝ (complex_coordinate_condition n ℝ)} {x : complex_coordinate_condition n ℝ} (h : x ∉ W) : ∃ φ : complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem mab_100 (S x : complex_coordinate_condition n ℝ) {O : Set (complex_coordinate_condition n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem positive_set_mem_nhds (φ : complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ) {x : complex_coordinate_condition n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure AnalyticParametrization {ι : Type} [Fintype ι] (W W' : Submodule ℝ (complex_coordinate_condition n ℝ)) (N : ι → complex_coordinate_condition n ℤ) (c : ι → complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (projective_line_zero_count (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (projective_line_zero_count (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • projective_line_zero_count (N j) ∈ W
def thi_100 {ι : Type} [Fintype ι] (N : ι → complex_coordinate_condition n ℤ) (c : ι → complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ) : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (projective_line_zero_count (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (complex_coordinate_condition n ℝ)} {N : ι → complex_coordinate_condition n ℤ} {c : ι → complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ}
theorem projection_eq_sub_sum (v : complex_coordinate_condition n ℝ) : thi_100 N c v = v - ∑ j, c j v • projective_line_zero_count (N j) := by simp [thi_100, LinearMap.sum_apply]
theorem AnalyticParametrization.exists_base_coordinates_of_galois_stable_line (h : AnalyticParametrization W₁ W' N c) {v} (wed_100 : v ∈ W₁) : thi_100 N c v = v := by simp [projection_eq_sub_sum, h.low _ v wed_100]
theorem AnalyticParametrization.polynomial_matrix_induction_step {N₀ : κ → complex_coordinate_condition n ℤ} {c₀ : κ → complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ} (h₀ : AnalyticParametrization W W₁ N₀ c₀) (h : AnalyticParametrization W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, projective_line_zero_count (N₀ j) ∈ W₁) : AnalyticParametrization W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ thi_100 N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.exists_base_coordinates_of_galois_stable_line (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.exists_base_coordinates_of_galois_stable_line (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, projection_eq_sub_sum, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v wed_100 => (congrArg (c₀ j) (h.exists_base_coordinates_of_galois_stable_line (le wed_100))).trans (h₀.low j v wed_100), fun j v wed_100 => h.low j v (le wed_100)⟩
  rem v wed_100 := by
    have := h₀.rem _ (h.rem v wed_100)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, projection_eq_sub_sum] using this
theorem parametrization_of_codim_one {z : complex_coordinate_condition n ℤ} {x : complex_coordinate_condition n ℝ} {φ : complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (projective_line_zero_count z) ≠ 0) (x0 : φ x ≠ 0)
    (m : projective_line_zero_count z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : AnalyticParametrization W W' (fun _ : Unit => z) fun _ => (φ (projective_line_zero_count z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v wed_100 := mul_eq_zero_of_right _ (h v wed_100)
  rem v wed_100 := map_coefficients_of_algebra_compatibility h x0 (le (sub_mem wed_100 (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem con_101 (V' : RootCorootAxioms n) (V : RootCorootAxioms n) : V ≤ V' → ∀ S ∈ derivation_residue_set V', S ∉ derivation_residue_set V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → complex_coordinate_condition n ℤ) (c : _), AnalyticParametrization (derivation_residue_set V) (derivation_residue_set V') N c ∧ ∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • projective_line_zero_count (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : derivation_residue_set V' ≤ derivation_residue_set V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := exists_monomial_expansion_2 s2
    obtain ⟨z, map_zeta_ratio_inv_action, s, s0, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_linear_map_of_period_uniformization s1 (inter_mem o (positive_set_mem_nhds φ (a ▸ one_pos)))
    have := sg φ s0 unit_equation_ratio_height_le
    exact ⟨Unit, _, _, _, parametrization_of_codim_one b this.ne' (a ▸ one_ne_zero) (mem_real_span_of_rational_duals map_zeta_ratio_inv_action) h, fun _ =>
      ⟨map_zeta_ratio_inv_action, ⟨s, s0, determinant_product_equations_of_fintype⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := exists_monomial_expansion_2 deformed_anticommutator
  have evr_100 : ∀ w ∈ derivation_residue_set V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have blm_100 : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, submodule_estimate_of_analytic_bounds⟩ := mab_100 S x o
  obtain ⟨z, map_zeta_ratio_inv_action, s, s0, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_linear_map_of_period_uniformization (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem submodule_estimate_of_analytic_bounds (positive_set_mem_nhds φ (by
    rwa [map_add, blm_100, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 unit_equation_ratio_height_le
  obtain ⟨ε, ε0, h_arg_10009⟩ := mab_100 S (-projective_line_zero_count z) o
  have m0 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ V ⊔ Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : projective_line_zero_count z ∈ derivation_residue_set (V ⊔ Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z}) := mem_real_span_of_rational_duals m0
  have up : derivation_residue_set (V ⊔ Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z}) ≤ derivation_residue_set V ⊔ Submodule.span ℝ {projective_line_zero_count z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [perfect_field_map_add, real_coordinate_scaling]
    exact Submodule.add_mem_sup (mem_real_span_of_rational_duals hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have mul_vec_eq_zero_of_det_ne_zero : S ∉ derivation_residue_set (V ⊔ Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z}) := fun y => s2 (map_coefficients_of_algebra_compatibility evr_100 p.ne' (up y) blm_100)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (evr_100 _ (mem_real_span_of_rational_duals (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 map_zeta_ratio_inv_action)) (S + ε • -projective_line_zero_count z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (mem_real_span_of_rational_duals map_zeta_ratio_inv_action))))
    (fun y => mul_vec_eq_zero_of_det_ne_zero ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem h_arg_10009 (positive_set_mem_nhds (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, blm_100, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (parametrization_of_codim_one evr_100 p.ne' p.ne' m up).polynomial_matrix_induction_step B (mul_vec_mem_of_generators le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨map_zeta_ratio_inv_action, ⟨s, s0, determinant_product_equations_of_fintype⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [projection_eq_sub_sum, map_sub, blm_100, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => mul_vec_eq_zero_of_det_ne_zero ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem con_100 : smooth_continuity_condition_2 := by
  intro n r V S O local_congruence_of_intertwining v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → complex_coordinate_condition n ℤ) (k : ι → ℕ) (c : _), AnalyticParametrization ⊥ (derivation_residue_set (V r)) N c ∧
      ∀ j, k j < r ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • projective_line_zero_count (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ derivation_residue_set (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v wed_100 => (sub_eq_zero.1 (B.rem v wed_100)).trans (e.sum_comp fun j => c j v • projective_line_zero_count (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • projective_line_zero_count (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v wed_100 => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ wed_100
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := con_101 _ _ (local_congruence_of_intertwining r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.polynomial_matrix_induction_step B' bot_le fun j => mem_real_span_of_rational_duals (local_congruence_of_intertwining (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := H j
    exact ⟨evr_100.trans r.lt_succ_self, blm_100, def_100, par_102.trans_eq (congrArg (c j) (B'.exists_base_coordinates_of_galois_stable_line (mul_vec_mem_of_generators (local_congruence_of_intertwining evr_100) (h _ (by omega)).1))).symm,
      fun v wed_100 => (congrArg (c j) (B'.exists_base_coordinates_of_galois_stable_line (mul_vec_mem_of_generators (local_congruence_of_intertwining evr_100.le) wed_100))).trans (auxiliary_height_bound v wed_100)⟩

end finite_scale_index.N.RootSubspaces
