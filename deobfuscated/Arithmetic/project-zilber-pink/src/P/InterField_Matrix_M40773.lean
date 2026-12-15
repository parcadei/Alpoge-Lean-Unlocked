import P.FieldRangeLeOfRatiosGenerate_M97992
import P.WeightedIrreducibilityBounds_M97843
import P.LieWordBoundOfInjectiveSumElim_M96937
import P.ExistsAlgEquivOfFixedValues_M51786

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntermediateFieldMatrices
open finite_scale_index Matrix
open integral_matrix_polynomial_bound (pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
theorem f670928 {F : ℕ → ℕ} (e2 : analytic_matrix_data.analytic_continuity_condition_6) (g : GradedFractionGenerators F) (lin : prime_finset_condition_6.intermediate_field_elimination_condition_1 F) : idempotent_component_hom (mem_succ_of_bounded_iteration F) := fun D R e s contract_wedge => by
  classical
  have := g.exi_103 s.1
  have n := s.2.1.1
  obtain ⟨sq, complex_linear_part_basis, -⟩ := e2 D e contract_wedge
  have cm := fun x => (complex_linear_part_basis x).1.trans (complex_linear_part_basis x).2.symm
  have matrix_transform_bound_mono_1 : ∀ i j, is_dependent_over_set (F R) (e.map Complex.ofReal i j) := fun i j => (AdjointGeneratingTriple.ContinuousPolynomialMaps.entry_dependent_of_commutes_ad s (p := e.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (congrArg (Matrix.map · Complex.ofReal) sq)) (fun x => (cm x).symm) i j).up g.image_mem_of_dual_frames
  refine ⟨fun i j => (matrix_transform_bound_mono_1 i j).up, ?_⟩
  generalize e.map Complex.ofReal = E at cm matrix_transform_bound_mono_1
  have c : Fintype.card (Fin D.n × Fin D.n) ≤ F R := by simpa using g.mul R n n
  let M : Matrix (Fin D.n × Fin D.n × Fin D.n) (Fin D.n × Fin D.n) ℂ := of fun q p =>
    (if p.1 = q.2.1 then (D.L.c q.1 p.2 q.2.2 : ℂ) else 0) - (if p.2 = q.2.2 then (D.L.c q.1 q.2.1 p.1 : ℂ) else 0)
  have hM : ∀ x, M *ᵥ x = 0 ↔ ∀ l, of x.curry * (D.L.c l).map Int.cast = (D.L.c l).map Int.cast * of x.curry := fun x => by
    simp [M, funext_iff, ← Matrix.ext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, sub_eq_zero, mul_comm (x _)]
  have z : ∀ (p : Prop) [Decidable p] i j k, is_dependent_over_set R (if p then (D.L.c i j k : ℂ) else 0) ∧ (if p then (D.L.c i j k : ℂ) else 0) ∈ (⊥ : Top.BoundedLieFiltration) :=
    fun p _ i j k => by
      split_ifs
      exacts [⟨AckermannBounds_1.exists_int_eq_coordinate (s.2.1.2 i j k) (by omega), intCast_mem _ _⟩, ⟨AckermannBounds_1.zero_is_dependent (by omega), zero_mem _⟩]
  have h := ((lin (F R) _ _ M 0 ⊥ (show 65536 ≤ F R by omega) c (fun _ _ => g.dependent_sub (z ..).1 (z ..).1) fun _ => AckermannBounds_1.zero_is_dependent (by omega)).1
    fun _ => ⟨zero_mem _, fun _ => sub_mem (z ..).2 (z ..).2⟩).1 (Function.uncurry E) ((hM _).2 fun l => show E * _ = _ * E by
      simpa [ad, Pi.single_apply] using cm (Pi.single l 1))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {y | M *ᵥ y = 0 ∧ prime_finset_condition_6.valuation_tuple_equivalent (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.BoundedLieFiltration)}
  have k := ((Submodule.finrank_le (Submodule.span ℂ {y | M *ᵥ y = 0 ∧ prime_finset_condition_6.valuation_tuple_equivalent (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.BoundedLieFiltration)})).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)).trans c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (y2 ▸ h)
  have mv : ∀ a, (of y)ᵀ *ᵥ a = ∑ i, a i • y i := fun a => funext fun p => by simp [mulVec, dotProduct, mul_comm]
  obtain ⟨a, ha, uniform_bound_self_adjoint_integral_matrix, -⟩ := ((lin (F (F R)) _ _ (of y)ᵀ (Function.uncurry E) ⊤ (show 65536 ≤ F (F R) by omega)
    ((Fintype.card_fin _).trans_le (by omega)) (fun p i => (mixed_anticommutator_eq_scaled_delta i).2.1 p) fun p => (matrix_transform_bound_mono_1 p.1 p.2).up).1
      fun _ => ⟨trivial, fun _ => trivial⟩).2 a ((mv a).trans ha)
  choose q hq using fun i p => IntermediateField.mem_bot.1 ((mixed_anticommutator_eq_scaled_delta i).2.2 p)
  have is_compatible_lie_extension : ((F (F R)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY : ∀ i p, (((((F (F R)).factorial : ℚ) * q i p).num : ℤ) : ℂ) = (F (F R)).factorial * y i p := fun i p => by
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (factorial_clears_denominator (K.P.dependent_of_injective_map (algebraMap ℚ ℂ) (hq i p ▸ (mixed_anticommutator_eq_scaled_delta i).2.1 p))), ← hq]
    simp
  have l := g.factorial_mem_prime_of_log_norm_bound (F (F R)) le_rfl
  refine ⟨_, fun i => a i / (F (F R)).factorial, fun i => of fun s t => (((F (F R)).factorial : ℚ) * q i (s, t)).num, fun i =>
    (g.joint_dependence_bound (uniform_bound_self_adjoint_integral_matrix i) (by simpa using AckermannBounds_1.exists_int_eq_coordinate (K := ℂ) (c := (F (F R)).factorial) (by simpa using l) (by omega))).up, fun i x => ?_,
    Matrix.ext fun s t => ?_⟩
  · rw [ad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Matrix.ext fun s t => Int.cast_injective (α := ℂ) ?_)
    have := congrArg (((F (F R)).factorial : ℂ) * ·) (congrFun₂ ((hM _).1 (mixed_anticommutator_eq_scaled_delta i).1 j) s t)
    simpa [mul_apply, hY, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  · refine (congrFun ha (s, t)).symm.trans ?_
    rw [mv, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ / _ * ((((((F (F R)).factorial : ℚ) * q i (s, t)).num : ℤ) : ℚ) : ℂ)
    rw [Rat.cast_intCast, hY, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ is_compatible_lie_extension]
    rfl
end PolynomialMethods.M.IntermediateFieldMatrices
