import P.AuxiliaryPolynomialBounds_M62117
import P.SumSqNormInnerMatrixMulVecEq_M67266
import P.ContDiffAtSmulFderivApply_M33808

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple
open finite_scale_index finite_scale_index.IsHypersurfacePresentation
open polynomial_differentiation_condition_1 (Sig_100)
variable {F G : ℕ → ℕ} {D : IsHypersurfacePresentation} {R R' B B' j k r M : ℕ} {κ : Type}
theorem scale_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem monotone_bound (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem stage_bound_mono_1 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem le_expanded_bound_of_level_le (j R : ℕ) : R ≤ A j R := stage_bound_mono_1 j.zero_le R
theorem specializes_of_normalized_monomials (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.con_101 b).trans (N.exi_138 b)
theorem graded_fraction_generators_of_nine_le (h : 9 ≤ j) : GradedFractionGenerators (A j) := ⟨monotone_bound j, stage_bound_mono_1 h⟩
theorem indicator_transform_le_smul (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := (le_expanded_bound_of_level_le 9 R).trans (g.le R)
theorem map_mul_eq_trace_mul (g : GradedFractionGenerators F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (indicator_transform_le_smul g) h R
theorem monotone_iterate_of_graded_generators (g : GradedFractionGenerators F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem graded_fraction_generators_iterate (g : GradedFractionGenerators F) (h : 0 < j) : GradedFractionGenerators F^[j] := ⟨monotone_iterate_of_graded_generators g j, fun R => (g.le R).trans (map_mul_eq_trace_mul g (j := 1) h R)⟩
theorem graded_bound_le_iterate (g : GradedFractionGenerators F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← scale_add, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem iterate_shift_le_ack (F : ℕ → ℕ) (j : ℕ) : mem_succ_of_bounded_iteration^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem is_dependent_over_set_mono {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem valuation_parameter_mono {K α : Type} [Field K] [WeightedAutomorphyFactor K α] {z : α} (h : dependent_automorphy_entries K R z) (l : R ≤ R') : dependent_automorphy_entries K R' z := fun i => is_dependent_over_set_mono (h i) l
theorem bounded_automorphy_mono_3 {α : Type} [WeightedAutomorphyFactor ℂ α] {S : α → Prop} (h : bounded_automorphy_condition R S) (l : R ≤ R') : bounded_automorphy_condition R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => is_dependent_over_set_mono (p.2 m) l⟩ ⟨q.1.trans l, fun m => is_dependent_over_set_mono (q.2 m) l⟩
theorem height_growth_bounds_mono (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, valuation_parameter_mono h.2.2 l⟩
theorem iterated_ideal_bounds_mono {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds R α) (l : R ≤ R') : IteratedIdealBounds R' α := fun i j => is_dependent_over_set_mono (h i j) l
theorem arithmetic_family_mono_3 (h : Ari_100 M R) (l : R ≤ R') : Ari_100 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem signed_level_realization_mono {Γ} (h : Sig_100 D Γ R) (l : R ≤ R') : Sig_100 D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem adjoint_orbit_approximation_mono {n} {γ : matrix_transformation_group n} (h : Adj_101 R γ) (l : R ≤ R') : Adj_101 R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem uniform_size_condition_mono (h : uniform_size_condition D M R) (l : R ≤ R') : uniform_size_condition D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, adjoint_orbit_approximation_mono u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨adjoint_orbit_approximation_mono u.1 l, u.2⟩⟩
theorem EventuallyRingHom.mono {x : κ → ℂ} (h : EventuallyRingHom R x) (l : R ≤ R') : EventuallyRingHom R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => is_dependent_over_set_mono (u.2 i) l⟩⟩
theorem FilteredCoefficientConditions.mono {y} (h : FilteredCoefficientConditions D R y) (l : R ≤ R') : FilteredCoefficientConditions D R' y := ⟨h.1, valuation_parameter_mono h.2 l⟩
theorem complex_coordinate_families_condition.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : complex_coordinate_families_condition D K j η f) (l : ∀ z, K z → K' z) : complex_coordinate_families_condition D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem base_point_free_section_bound {η : _ → Fin r → ℂ} (h : analytic_matrix_data.AnalyticParametrization M k η) : ProjectiveThetaUniformization D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  polynomial_differential_condition_15.K.tripotent_decomposition_congr (polynomial_differential_condition_15.K.homogeneous_eval_tripotent_decomposition (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem BoundedLevelPresentation.mono {Γ} {u : _ → Fin r → ℂ} (h : BoundedLevelPresentation F D B Γ k u) : BoundedLevelPresentation G D B Γ k u :=
  ⟨⟨signed_level_realization_mono h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.exists_valuation_comparison_family, h.sep⟩
theorem theta_number_field_differential_condition.mono (h : theta_number_field_differential_condition F) : theta_number_field_differential_condition G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem weighted_valuation_extension_condition_2.mono (h : weighted_valuation_extension_condition_2 F) : weighted_valuation_extension_condition_2 G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨height_growth_bounds_mono (a j).1 (f _), (a j).2.1, iterated_ideal_bounds_mono (a j).2.2.1 (f _), iterated_ideal_bounds_mono (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem auxiliary_polynomial_specialization_condition.mono (h : auxiliary_polynomial_specialization_condition F) : auxiliary_polynomial_specialization_condition G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨signed_level_realization_mono u.1 (f _), u.2⟩
theorem iterated_ideal_inverse_bounds_condition.mono (h : iterated_ideal_inverse_bounds_condition F) : iterated_ideal_inverse_bounds_condition G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨iterated_ideal_bounds_mono u.1 (f _), iterated_ideal_bounds_mono u.2.1 (f _), u.2.2⟩
omit f in
theorem valuation_reduction_iterate_succ (g : GradedFractionGenerators F) (h : valuation_reduction_principle F) (j : ℕ) : valuation_reduction_principle F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := map_mul_eq_trace_mul g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (height_growth_bounds_mono s (map_mul_eq_trace_mul g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => uniform_size_condition_mono ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem FilteredSectionBounds.mono (h : FilteredSectionBounds F D R) : FilteredSectionBounds G D R' := ⟨height_growth_bounds_mono h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.torsion_vanishing_of_degree_bound B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => uniform_size_condition_mono (h.gen B (l.trans b) M m) (f _)⟩
theorem bounded_field_extension_condition.mono (h : bounded_field_extension_condition F D R) : bounded_field_extension_condition G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem BaseChangeCompatibility.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → Prop} (h : BaseChangeCompatibility F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    BaseChangeCompatibility G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end PolynomialMethods.AdjointGeneratingTriple
