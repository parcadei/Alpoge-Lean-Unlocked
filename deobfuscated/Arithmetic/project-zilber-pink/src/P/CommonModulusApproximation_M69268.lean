module

public import P.AffineRelationSystem_M00514

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (observable_relation_prime_power_zero_one coordinate_pair_relation siegel_uniformization_fst_of_prod_1 uniformization_right)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (reindex_inv_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (TupleClosureAxioms valuation_bound_of_canonical_data eventually_mul_pow_le_scale eventually_le_scale eventually_bin_entropy_bound aeval_bind_of_aeval_eq)
export _root_.Ari_102.PrimeLocalAnalysis (eventually_le_scale_parameter eval_threshold_atom eventually_encoding_size_bounds_1 measure_lift_add_error_le derivation_residue_set)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (t)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures
open MetricCone ModularMeasure_3

structure CommonModulusApproximation_1 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  neg_eq_of_pairing_le_neg_two : 2 ≤ q'
  lie_representation_subquotient : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧
    thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ 2 * s.J⁻¹ ^ 5
  exists_invariant_lift_mod_submodule : ∀ Y : characteristic_locus → ZMod q', siegel_uniformization_1 Y → ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧
    thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem observable_residual_left {q : ℕ} (X : characteristic_locus → ZMod q) : observable_relation (exists_uniform_adjoint_residual_bound X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem prime_power_condition_reindex {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V)
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hV : observable_relation V Z) {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g Z = Z) :
    prime_power_residue_family_condition s (prime_power_lift_condition_reindex g E) V :=
  reindex_eq_of_observable hg hV ▸ h.prime_power_lift_condition_reindex (int_109.smooth_curve_pair_function hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev complex_vector_action (v : ℕ) : characteristic_locus → ZMod q := prime_power_lift_condition_reindex (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem observable_relation_complex_action {Δ : Type} {Z : characteristic_locus → Δ} (hX : observable_relation B.X Z) (hY : observable_relation B.Y Z) (v : ℕ) :
    observable_relation (complex_vector_action B v) Z := by
  rw [complex_vector_action, B.coordinate_variable v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem trace_bound_composition (v : ℕ) : observable_relation (exi_114 B.X B.Y) (exi_114 B.Y (complex_vector_action B v)) := by
  intro ω ω' e
  have e₁ : exists_geometric_bound_of_generators q' B.prime_exponent ω = exists_geometric_bound_of_generators q' B.prime_exponent ω' := congrArg Prod.fst e
  have e₂ : complex_vector_action B v ω = complex_vector_action B v ω' := congrArg Prod.snd e
  rw [complex_vector_action, B.coordinate_variable v] at e₂
  simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem parameter_set_smul {X : Type} [MulAction residue_coordinate_space X] {z : X} (hz : bou_100 (exi_114 B.X B.Y) z) (v : ℕ) :
    bou_100 (exi_114 B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (observable_relation_complex_action B (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (FiniteMeasureModels.coordinate_pair_relation _ _) v ω ω' e) ?_
  have hY := congrFun (B.directional_valuation v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem reindex_vector_action_add {g : residue_coordinate_space} {X₀ : characteristic_locus → ZMod q} (hX : prime_power_lift_condition_reindex g B.X = fun ω => B.X ω + X₀ ω)
    (hY : prime_power_lift_condition_reindex g B.Y = B.Y) (v : ℕ) : prime_power_lift_condition_reindex g (complex_vector_action B v) = fun ω => complex_vector_action B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.coordinate_variable v)
  have hY' : exists_geometric_bound_of_generators q' B.prime_exponent (g.1.symm ω) = exists_geometric_bound_of_generators q' B.prime_exponent ω := congrFun hY ω
  have hX' : exists_geometric_bound_of_generators q B.prime_level (g.1.symm ω) = exists_geometric_bound_of_generators q B.prime_level ω + X₀ ω := congrFun hX ω
  change prime_power_lift_condition_reindex (B.g v) (exists_geometric_bound_of_generators q B.prime_level) (g.1.symm ω) = prime_power_lift_condition_reindex (B.g v) (exists_geometric_bound_of_generators q B.prime_level) ω + X₀ ω
  rw [e, e]
  simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, hY', hX']
  ring

variable (h : CommonModulusApproximation_1 s m q q')
include h
theorem CommonModulusApproximation_1.uniformization_of_vector_action (v : ℕ) : siegel_uniformization_1 (exi_114 (complex_vector_action B v) B.Y) := by
  have e : exi_114 (complex_vector_action B v) B.Y = prime_power_lift_condition_reindex (B.g v) (exi_114 B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.directional_valuation v) ω).symm
  exact e ▸ (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two).prime_power_lift_condition_reindex (B.g v)

theorem CommonModulusApproximation_1.exception_bound_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem CommonModulusApproximation_1.measure_lift_add_error_le {v : ℕ} (wed_100 : v ≤ 6) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound (complex_vector_action B v) ω ≠ exists_uniform_adjoint_residual_bound B.X ω + v * exists_uniform_adjoint_residual_bound B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two)
  have hb : ∀ ω, |((v * exists_uniform_adjoint_residual_bound B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast wed_100) (abs_residue_representative_le_modulus _ _) (abs_nonneg _) (by norm_num)
  rw [complex_vector_action, B.coordinate_variable v]
  exact (PrimeLocalAnalysis.measure_lift_add_error_le hX (indep_of_observable_relation hi fun _ _ e => by simp only [exists_uniform_adjoint_residual_bound, e]) hb).trans h.wrap

theorem CommonModulusApproximation_1.gluing_exception_measure_bound {E₁ E₂ : characteristic_locus → ZMod m} {a b : ℝ} (h₁ : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.X) ω) ≤ a)
    (h₂ : thi_100 (fun ω => E₂ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ b) {v : ℕ} (wed_100 : v ≤ 6) :
    thi_100 (fun ω => homogeneous_gluing_base_change E₁ E₂ v ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (complex_vector_action B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine measure_le_add_of_cover (measure_or_le h₁ h₂) (h.measure_lift_add_error_le B wed_100) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [homogeneous_gluing_base_change, n₁.1, n₁.2, derivation_residue_set, n₂]; push_cast; ring

theorem CommonModulusApproximation_1.gluing_exception_measure {E E₂ : characteristic_locus → ZMod m} {a b : ℝ}
    (h₁ : thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (complex_vector_action B 6)) ω) ≤ a)
    (h₂ : thi_100 (fun ω => E₂ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ b) :
    thi_100 (fun ω => homogeneous_gluing_base_change E E₂ (-6) ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine measure_le_add_of_cover (measure_or_le h₁ h₂) (h.measure_lift_add_error_le B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [homogeneous_gluing_base_change, n₁.1, n₁.2, derivation_residue_set, n₂]; push_cast; ring

theorem CommonModulusApproximation_1.residual_bound_reindex {E : characteristic_locus → ZMod m} {v : ℕ} (hE : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (complex_vector_action B v))) :
    prime_power_residue_family_condition s (prime_power_lift_condition_reindex (B.g v)⁻¹ E) (exists_uniform_adjoint_residual_bound B.X) := by
  have := hE.prime_power_lift_condition_reindex ((FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h.uniformization_of_vector_action B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show prime_power_lift_condition_reindex (B.g v)⁻¹ (exists_uniform_adjoint_residual_bound (complex_vector_action B v)) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex (B.g v)⁻¹ (complex_vector_action B v)) from rfl, reindex_inv_reindex] at this

theorem CommonModulusApproximation_1.local_residual_bound : Loc (exists_uniform_adjoint_residual_bound B.Y) :=
  (FiniteMeasureModels.uniformization_right (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two)).1.comp fun x => (x.val : ℤ)

theorem CommonModulusApproximation_1.residue_condition_reindex {E : characteristic_locus → ZMod m} (hE : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y)) (v : ℕ) :
    prime_power_residue_family_condition s (prime_power_lift_condition_reindex (B.g v)⁻¹ E) (exists_uniform_adjoint_residual_bound B.Y) :=
  prime_power_condition_reindex hE (FiniteMeasureModels.uniformization_right (B.eventually_norm_sub_fderiv_le_second_variable h.two h.neg_eq_of_pairing_le_neg_two)).1 (observable_residual_left _)
    ((congrArg (prime_power_lift_condition_reindex (B.g v)⁻¹) (B.directional_valuation v).symm).trans (reindex_inv_reindex _ _))

end Box

theorem polynomial_bound_le_six (v : Fin 3) : polynomial_bound_by_sixth_power v ≤ 6 := by
  fin_cases v <;> simp [polynomial_bound_by_sixth_power]

theorem residue_disagreement_le_div {s : Sc} {m : ℕ} [NeZero m] {E E' : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V)
    (h' : prime_power_residue_family_condition s E' V) : thi_100 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (measure_le_add_of_cover h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem eventually_seven_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_scale 7] with s blo_104 p
  exact_mod_cast blo_104.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem four_mul_le_inv_of_sq_bound {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have hlo_200 := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have h_loc_12444 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) hlo_200
  norm_num at h_loc_12444 h4
  nlinarith

theorem weight_pairing_measure_bound (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    AffineRelationSystem ((p.1 : ℕ) ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_bin_entropy_bound 2, eventually_le_scale 2, eventually_le_scale_parameter 5, eval_threshold_atom (n * (C₀ + 1) + 1), aeval_bind_of_aeval_eq 1 2,
    eventually_mul_pow_le_scale 1 1] with s hF blo_104 hl ht hlt h_loc_1392 p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact blo_104
  have mul_vec_mem_kernel : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg mul_vec_mem_kernel 3]
  have exc_101 : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one mul_vec_mem_kernel (by linarith) (show 3 ≠ 0 by norm_num)], four_mul_le_inv_of_sq_bound hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem eventually_scale_cutoff_bounds (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → CommonModulusApproximation_1 s ((p.1 : ℕ) ^ n) (s.hom_100 n C₀ k') (s.hom_100 n C₀ k) := by
  filter_upwards [eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀), eventually_le_scale 8] with s hs blo_104 p k k' hk hk'
  have h_loc_16021 : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.exists_valuation_adapted_coordinates n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) blo_104 15, pow_pos h_loc_16021 5]
  refine ⟨s.two_le_homogeneous_vanishing_bound _ _ _, s.two_le_homogeneous_vanishing_bound _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.hom_100]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have h_loc_9582 : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_loc_16021]; exact blo_104
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 h_loc_16021.le) 4]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
