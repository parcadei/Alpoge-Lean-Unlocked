module

public import P.AffineRelationSystem_M08893

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasures
open MetricCone ModularMeasure_3

structure CommonModulusApproximation_1 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  neg_eq_of_pairing_le_neg_two : 2 ≤ q'
  lie_representation_subquotient : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ 2 * s.J⁻¹ ^ 5
  exists_invariant_lift_mod_submodule : ∀ Y : characteristic_locus → ZMod q', siegel_uniformization_1 Y → ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem observable_residual_left {q : ℕ} (X : characteristic_locus → ZMod q) : observable_relation (exists_uniform_adjoint_residual_bound X) X := by analytic_polynomial_condition_holds_2

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev complex_vector_action (v : ℕ) : characteristic_locus → ZMod q := prime_power_lift_condition_reindex (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem observable_relation_complex_action {Δ : Type} {Z : characteristic_locus → Δ} (hX : observable_relation B.X Z) (hY : observable_relation B.Y Z) (v : ℕ) : observable_relation (complex_vector_action B v) Z :=
  fun ω ω' e => by simp only [complex_vector_action, B.coordinate_variable, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem trace_bound_composition (v : ℕ) : observable_relation (exi_114 B.X B.Y) (exi_114 B.Y (complex_vector_action B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [complex_vector_action, B.coordinate_variable, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem parameter_set_smul {X : Type} [MulAction residue_coordinate_space X] {z : X} (hz : bou_100 (exi_114 B.X B.Y) z) (v : ℕ) :
    bou_100 (exi_114 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (observable_relation_pair_1 (observable_relation_complex_action B (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) v) 
    (observable_relation_trans (fun ω ω' e => (congrFun (B.directional_valuation v) ω).trans (e.trans (congrFun (B.directional_valuation v) ω').symm)) (coordinate_pair_relation _ _)))
omit [NeZero q] [NeZero q'] in
theorem reindex_vector_action_add {g : residue_coordinate_space} {X₀ : characteristic_locus → ZMod q} (hX : prime_power_lift_condition_reindex g B.X = fun ω => B.X ω + X₀ ω) (hY : prime_power_lift_condition_reindex g B.Y = B.Y)
    (v : ℕ) : prime_power_lift_condition_reindex g (complex_vector_action B v) = fun ω => complex_vector_action B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [complex_vector_action, B.coordinate_variable]
  simp only [prime_power_lift_condition_reindex, Function.comp_apply, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e₁, e₂]
  ring

variable (h : CommonModulusApproximation_1 s m q q')
include h
theorem CommonModulusApproximation_1.uniformization_of_vector_action (v : ℕ) : siegel_uniformization_1 (exi_114 (complex_vector_action B v) B.Y) := by
  have := (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two).prime_power_lift_condition_reindex (B.g v)
  rwa [show prime_power_lift_condition_reindex (B.g v) (exi_114 B.X B.Y) = exi_114 (complex_vector_action B v) (prime_power_lift_condition_reindex (B.g v) B.Y) from rfl, B.directional_valuation] at this
theorem CommonModulusApproximation_1.exception_bound_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem CommonModulusApproximation_1.measure_lift_add_error_le {v : ℕ} (wed_100 : v ≤ 6) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound (complex_vector_action B v) ω ≠ exists_uniform_adjoint_residual_bound B.X ω + v * exists_uniform_adjoint_residual_bound B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨h_loc_6993, -, i⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two)
  rw [complex_vector_action, B.coordinate_variable]
  refine (Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le h_loc_6993 (indep_of_observable_relation i (by analytic_polynomial_condition_holds_2)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast wed_100) (abs_residue_representative_le_modulus _ ω) (abs_nonneg _) (by norm_num)
theorem CommonModulusApproximation_1.gluing_exception_measure_bound {E₁ E₂ : characteristic_locus → ZMod m} {a b : ℝ} (h₁ : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.X) ω) ≤ a)
    (h₂ : thi_100 (fun ω => E₂ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ b) {v : ℕ} (wed_100 : v ≤ 6) :
    thi_100 (fun ω => homogeneous_gluing_base_change E₁ E₂ v ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (complex_vector_action B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  measure_le_add_of_cover (measure_or_le h₁ h₂) (h.measure_lift_add_error_le B wed_100) fun ω e e' => by
    simp only [not_or, not_not, derivation_residue_set] at e e' ⊢
    simp [homogeneous_gluing_base_change, e.1, e.2, e']
theorem CommonModulusApproximation_1.gluing_exception_measure {E E₂ : characteristic_locus → ZMod m} {a b : ℝ} (h₁ : thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (complex_vector_action B 6)) ω) ≤ a)
    (h₂ : thi_100 (fun ω => E₂ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ b) :
    thi_100 (fun ω => homogeneous_gluing_base_change E E₂ (-6) ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  measure_le_add_of_cover (measure_or_le h₁ h₂) (h.measure_lift_add_error_le B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, derivation_residue_set] at e e' ⊢
    simp [homogeneous_gluing_base_change, e.1, e.2, e']
theorem CommonModulusApproximation_1.residual_bound_reindex {E : characteristic_locus → ZMod m} {v : ℕ} (hE : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (complex_vector_action B v))) : prime_power_residue_family_condition s (prime_power_lift_condition_reindex (B.g v)⁻¹ E) (exists_uniform_adjoint_residual_bound B.X) := by
  have := hE.prime_power_lift_condition_reindex ((uniform_pair_iff.1 (h.uniformization_of_vector_action B v)).1.1.smooth_curve_pair_function (observable_residual_left _)) (B.g v)⁻¹
  rwa [show prime_power_lift_condition_reindex (B.g v)⁻¹ (exists_uniform_adjoint_residual_bound (complex_vector_action B v)) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex (B.g v)⁻¹ (complex_vector_action B v)) from rfl, reindex_inv_reindex] at this
theorem CommonModulusApproximation_1.local_residual_bound : Loc (exists_uniform_adjoint_residual_bound B.Y) := (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two).1.smooth_curve_pair_function (by analytic_polynomial_condition_holds_2)
theorem CommonModulusApproximation_1.residue_condition_reindex {E : characteristic_locus → ZMod m} (hE : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y)) (v : ℕ) : prime_power_residue_family_condition s (prime_power_lift_condition_reindex (B.g v)⁻¹ E) (exists_uniform_adjoint_residual_bound B.Y) := by
  have := hE.prime_power_lift_condition_reindex (h.local_residual_bound B) (B.g v)⁻¹
  rwa [show prime_power_lift_condition_reindex (B.g v)⁻¹ (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex (B.g v)⁻¹ B.Y) from rfl,
    show prime_power_lift_condition_reindex (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.directional_valuation v).symm).trans (reindex_inv_reindex _ _)] at this
end Box

theorem polynomial_bound_le_six (v : Fin 3) : polynomial_bound_by_sixth_power v ≤ 6 := by revert v; decide
theorem residue_disagreement_le_div {s : Sc} {m : ℕ} [NeZero m] {E E' : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) (h' : prime_power_residue_family_condition s E' V) :
    thi_100 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ measure_le_add_of_cover h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem prime_power_condition_reindex {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) {Δ : Type}
    {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hV : observable_relation V Z) {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g Z = Z) : prime_power_residue_family_condition s (prime_power_lift_condition_reindex g E) V :=
  reindex_eq_of_observable hg hV ▸ h.prime_power_lift_condition_reindex (int_109.smooth_curve_pair_function hV) g

theorem eventually_seven_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_scale 7] with s blo_104 p
  exact_mod_cast (blo_104.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem weight_pairing_measure_bound (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    AffineRelationSystem ((p.1 : ℕ) ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_scale_bounds, eventually_bin_entropy_bound 1, eval_threshold_atom (n * (C₀ + 1)), aeval_bind_of_aeval_eq 1 2, eventually_le_scale_parameter 80, eventually_le_scale 2] with
    s ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ exists_uniform_approximation_exponent hn hl h80 blo_104 p
  have h_loc_16021 : 0 < s.J := by linarith
  have hlo_200 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have lie_representation_mem_chart : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have exists_uniform_residue_bound : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hlo_200.le, by unfold Sc.weight_pairing_of_twisted_conjugacy; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, exists_uniform_residue_bound⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := exists_uniform_approximation_exponent _ _ (by positivity) share (exists_uniform_residue_bound.trans (by linarith))
    rw [Sc.inu_100, pow_one, pow_one, ← le_div_iff₀' hlo_200] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem eventually_scale_cutoff_bounds (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    CommonModulusApproximation_1 s ((p.1 : ℕ) ^ n) (s.hom_100 n C₀ k') (s.hom_100 n C₀ k) := by
  filter_upwards [eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega), eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega), eventually_le_scale 18] with
    s lie_representation_subquotient ⟨_, _, base⟩ blo_104 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.exists_valuation_adapted_coordinates n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have abs_entry_le_vanishing_bound : ∀ i, 1 ≤ i → s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_homogeneous_vanishing_bound _ _ _, s.two_le_homogeneous_vanishing_bound _ _ _, fun X hX => (lie_representation_subquotient _ X (abs_entry_le_vanishing_bound k' (by omega)) hX).2 p,
    fun Y hY => (lie_representation_subquotient _ Y (abs_entry_le_vanishing_bound k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.hom_100 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.hom_100, Sc.hom_100]
    push_cast
    have pow : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * s.exists_valuation_adapted_coordinates n C₀ := by gcongr
      _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end Ari_102.PrimeLocalAnalysis.ModularMeasures
