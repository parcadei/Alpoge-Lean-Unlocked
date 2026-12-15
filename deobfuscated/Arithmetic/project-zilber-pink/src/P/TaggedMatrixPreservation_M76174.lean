module

public import P.ExistsBoundAfterMatrixMap_M25886
public import P.NormKroneckerEqMul_M02656
public import P.PairedIntegralsEqDiagonal_M76592

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

variable {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {I : Finset indexed_three_by_three_matrix} (F : ConfigurationFieldModel r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def BoundedLevelPresentation (u : F.C) : Prop := u = F.pc configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ u = F.exists_injective_matrix_extension x b
def admissible_matrix_parameter (τ : F.R) : Prop := τ = F.pr configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ τ = F.sτ x b

theorem matrix_norm_one_eq_card (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.matrix_bound_of_integer_weights (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← FilteredMatrixGauge.exists_integral_reindexing _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem matrix_bound_of_integer_weights [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, BoundedLevelPresentation F (a i)) (v : Matrix μ ι ℚ) :
    regular_field_matrix_condition F.r (F.pc configuration_space.exists_bounded_local_ideal_expansion) (F.pr configuration_space.exists_bounded_local_ideal_expansion) a v :=
  fun c hc => F.matrix_bound_of_integer_weights a v c hc ha

theorem matrix_condition_of_entrywise [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, admissible_matrix_parameter F (b k)) (v : Matrix κ μ ℚ) :
    regular_coordinate_relation F.r (F.pc configuration_space.exists_bounded_local_ideal_expansion) (F.pr configuration_space.exists_bounded_local_ideal_expansion) b v :=
  fun c hc => F.matrix_condition_of_entrywise b v c hc hb

structure TaggedMatrixPreservation {C R : Type} (r : FinitelyGeneratedRelAlgClosedBase C R) (trace_mul_nilpotent_eq_zero : F.C → C) (fr : F.R → R) : Prop where
  matrix_norm_scaling_smul : r.MatrixNormScaling
  level_eq_mul_next : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map trace_mul_nilpotent_eq_zero ∘ a) m = F.r.N b a m
  right_index_matrix_condition : ∀ u, BoundedLevelPresentation F u → r.regular_function_pair_condition (trace_mul_nilpotent_eq_zero u) (trace_mul_nilpotent_eq_zero (F.pc configuration_space.exists_bounded_local_ideal_expansion))
  relation_of_eventually_weight_nonpos : ∀ τ, admissible_matrix_parameter F τ → r.regular_parameter_condition (fr τ) (fr (F.pr configuration_space.exists_bounded_local_ideal_expansion))

variable {F} {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} {trace_mul_nilpotent_eq_zero : F.C → C} {fr : F.R → R} {ρ : MonotoneSubspacePair r}

def approximation_submodule_condition (trace_mul_nilpotent_eq_zero : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : NumberFieldApproximationData ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, BoundedLevelPresentation F u ∧ admissible_matrix_parameter F τ ∧ U = prime_degree_bounds_map_cast_int_matrix W (trace_mul_nilpotent_eq_zero u) ∧ U = local_bound_matrix_image W (fr τ)

theorem norm_scale_zero (b : ℝ) : norm_scale 0 b = 0 ∨ norm_scale 0 b = 1 := by
  unfold norm_scale
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace TaggedMatrixPreservation
variable (E : TaggedMatrixPreservation F r trace_mul_nilpotent_eq_zero fr) (W : NumberFieldApproximationData ρ (trace_mul_nilpotent_eq_zero (F.pc configuration_space.exists_bounded_local_ideal_expansion)) (fr (F.pr configuration_space.exists_bounded_local_ideal_expansion)))
include E

theorem gauge_eq_exp_sq_dist (b : Tag F.R) (a : Tag F.C) : r.tendsto_of_flat_valuation_transfer (b.map fr) (a.map trace_mul_nilpotent_eq_zero) = F.r.tendsto_of_flat_valuation_transfer b a :=
  congrArg _ (E.level_eq_mul_next (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem bounded_multiplier_of_rational_matrix {a : ι → F.C} (ha : ∀ i, BoundedLevelPresentation F (a i)) (q : Matrix μ ι ℚ) :
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (trace_mul_nilpotent_eq_zero (a i))) =
      F.r.N (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 a) q := by
  rw [MatrixSpans.bounded_multiplier_of_rational_matrix (W := W) (fun i => E.right_index_matrix_condition _ (ha i)) q]
  exact congrArg _ (E.level_eq_mul_next (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 a) q)

theorem matrix_image_measure_bound [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, admissible_matrix_parameter F (b k)) (p : Matrix κ μ ℚ) :
    Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (fr (b k))) =
      Fintype.card μ - F.r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion) p := by
  rw [MatrixSpans.matrix_image_measure_bound (W := W) (fun k => E.relation_of_eventually_weight_nonpos _ (hb k)) p, ← matrix_norm_one_eq_card F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.level_eq_mul_next (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion) 1)
    (E.level_eq_mul_next (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion) p)

theorem rank_top_eq_card : Fin_101.eta_100 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.matrix_image_measure_bound W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [exists_complementary_rank_minor, F.r.zero] using h

theorem configuration_matrix_condition (h : MatrixMoveCompatibility r₀) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) :
    regular_function_pairing r (fun (_ : Bool) y => trace_mul_nilpotent_eq_zero (F.pc (configuration_condition_transform x y))) (fun _ y => fr (F.pr (configuration_condition_transform x y)))
      fun _ _ => configuration_space.pairing_eq_weighted_sum I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.level_eq_mul_next _ _ m).trans (F.agree (fun k => ⟨configuration_condition_transform x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨configuration_condition_transform x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.configuration_condition_transform _) fun _ => hx.configuration_condition_transform _)

theorem transformed_profile_identity (h : MatrixMoveCompatibility r₀) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (b : ℝ) :
    approximation_submodule_condition trace_mul_nilpotent_eq_zero fr W (W.read Unit
      (ρ.mat_100 ⟨fr (F.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩ (fun y => trace_mul_nilpotent_eq_zero (F.pc (configuration_condition_transform x y))) 0 b)) := by
  have hI := E.configuration_matrix_condition h hx
  have hc : ∀ _ : Bool, trace_mul_nilpotent_eq_zero (F.pc (configuration_condition_transform x 0)) = trace_mul_nilpotent_eq_zero (F.pc configuration_space.exists_bounded_local_ideal_expansion) := fun _ => by simp [configuration_condition_transform]
  have hr : ∀ _ : Bool, fr (F.pr (configuration_condition_transform x 0)) = fr (F.pr configuration_space.exists_bounded_local_ideal_expansion) := fun _ => by simp [configuration_condition_transform]
  rcases (Real.sqrt_nonneg (configuration_space.pairing_eq_weighted_sum I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := local_height_comparison_1 ρ ⟨fr (F.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩ (fun y => trace_mul_nilpotent_eq_zero (F.pc (configuration_condition_transform x y))) 0 b
    have hl := read_mass_eq_relative_value W le_sup_right (S := ρ.mat_100 _ _ 0 b) (by rwa [int_102.Sub.pow_unit_1])
      (by simpa [configuration_condition_transform, int_102.Sub.pow_unit_1] using h2)
    rw [int_102.Sub.pow_unit_1, hI.relative_measure_eq_exp_mul_scale hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases norm_scale_zero b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [hl, Fin_101.bottom_weight_eq_zero])).symm
    · exact Or.inr (Or.inl (Fin_101.eq_of_le_of_rank_ge le_top (by rw [hl, E.rank_top_eq_card W])))
  have hs : 0 < configuration_weight_3 I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have aev_102 := F.source x b hx hs
  have polynomial_growth_of_matrix_bounds := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.sup_kernel_eq_local_mean hc hr ρ E.matrix_norm_scaling_smul true hG ⟨E.right_index_matrix_condition _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.gauge_eq_exp_sq_dist _ _).trans_le (aev_102.kill y hy), aev_102.mass.trans_eq (E.gauge_eq_exp_sq_dist _ _).symm⟩ 0]
    rfl
  · rw [← hI.inf_sup_eq_local_bound hc hr ρ E.matrix_norm_scaling_smul true hG ⟨E.relation_of_eventually_weight_nonpos _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.gauge_eq_exp_sq_dist _ _).trans_le (polynomial_growth_of_matrix_bounds.kill y hy), polynomial_growth_of_matrix_bounds.mass.trans_eq (E.gauge_eq_exp_sq_dist _ _).symm⟩ 0]
    rfl
end TaggedMatrixPreservation

variable {W : NumberFieldApproximationData ρ (trace_mul_nilpotent_eq_zero (F.pc configuration_space.exists_bounded_local_ideal_expansion)) (fr (F.pr configuration_space.exists_bounded_local_ideal_expansion))}

theorem exists_rational_matrix_domain_witness {U : ι → W.N.Sub Unit} (hU : ∀ i, approximation_submodule_condition trace_mul_nilpotent_eq_zero fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, BoundedLevelPresentation F (a i)) ∧
      exists_independent_test_columns q U = exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (trace_mul_nilpotent_eq_zero (a i)) := by
  have : ∀ i, ∃ u v, BoundedLevelPresentation F u ∧ homogeneous_gradient_estimate (fun m => q m i) (U i) = homogeneous_gradient_estimate v (prime_degree_bounds_map_cast_int_matrix W (trace_mul_nilpotent_eq_zero u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, homogeneous_gradient_estimate, int_102.Sub.map_bot_1]; exact (int_102.Sub.map_zero_matrix _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, auxiliary_space_eq_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha wed_100 using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => wed_100 i⟩

theorem exists_rational_matrix_image_witness {K : κ → W.N.Sub Unit} (hK : ∀ k, approximation_submodule_condition trace_mul_nilpotent_eq_zero fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, admissible_matrix_parameter F (b k)) ∧
      exists_complementary_rank_minor p K = exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), admissible_matrix_parameter F τ ∧
      exi_108 (fun _ m => p k m) (K k) = exi_108 (fun _ m => v m) (local_bound_matrix_image W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, local_matrix_image_eq_bot]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (int_102.Sub.matrix_comap_top _).trans (int_102.Sub.matrix_preimage_zero _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb wed_100 using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => wed_100 k⟩

end Ari_102.FiniteConfigurations.MatrixSpans
