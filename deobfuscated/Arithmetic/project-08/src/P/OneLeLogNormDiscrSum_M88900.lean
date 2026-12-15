import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open scoped NNReal

namespace FinsetEnumeration_1

variable {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ}

theorem half_mul_le_one_1 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem single_one_le_one (β β' : G.FilteredNilpotentGenerators T.dep) : (Pi.single β (1 : ℝ≥0) : G.FilteredNilpotentGenerators T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | eva_108
  · simp
  · simp [eva_108]

theorem periodic_relation_of_coefficients (h : T.AdmissibleHeightParameters) (l : T.ι) : ∃ β : G.FilteredNilpotentGenerators T.dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_filtered_generators_le_1 (h : T.AdmissibleHeightParameters) : Fintype.card (G.FilteredNilpotentGenerators T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.FilteredNilpotentGenerators T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.FilteredNilpotentGenerators T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem card_le_of_surj_on (h : T.AdmissibleHeightParameters) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  unfold G.o097893
  exact (Finset.card_le_univ _).trans (card_filtered_generators_le_1 h)

theorem one_le_log_norm_discr_sum (h : CubicSplittingHeightData T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem card_mul_le_mul_cube (h : CubicSplittingHeightData T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := one_le_log_norm_discr_sum h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem abs_cubic_coefficient_le (h : CubicSplittingHeightData T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_log_norm_discr_sum h
  have h3 := card_mul_le_mul_cube h
  have hA := h.A
  have h_ne_zero_861 := s.cartan_matrix_a_pos_def
  rw [abs_le]; constructor <;> linarith

theorem abs_shifted_sum_le_two_mul_cube (h : CubicSplittingHeightData T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_log_norm_discr_sum h
  have h3 := card_mul_le_mul_cube h
  have hA := h.A
  have h_ne_zero_861 := s.cartan_matrix_a_pos_def
  have h_lt_168 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.period_index_pos.le
  have hN := h.N
  have h_lt_1263 : 0 < s.ε * s.N := mul_pos s.ε_pos s.period_index_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_mul_height_le_cubic (h : CubicSplittingHeightData T s m) {γ : ℝ} (h_ne_zero_669 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_log_norm_discr_sum h
  have h3 := card_mul_le_mul_cube h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right h_ne_zero_669 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg h_ne_zero_669 s.period_index_pos.le
  rw [abs_le]; constructor <;> linarith

theorem abs_weighted_difference_le_two_mul_cube (h : CubicSplittingHeightData T s m) (U : Finset T.ι) {θ : ℝ} (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.o097893 T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_log_norm_discr_sum h
  have h3 := card_mul_le_mul_cube h
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.o097893 T.dep U ≤ m ^ 2 := (card_le_of_surj_on h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have h_ne_zero_861 := s.cartan_matrix_a_pos_def
  have h_le_7058 : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA h_ne_zero_861.le (sq_nonneg _)
  have h_loc_14487 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have h_le_1795 : 0 ≤ (G.o097893 T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_861.le
  have h_le_4186 : θ * s.N ≤ θ := mul_le_of_le_one_right h_ne_zero_1249 h.N
  have h_le_3602 : 0 ≤ θ * s.N := mul_nonneg h_ne_zero_1249 s.period_index_pos.le
  rw [abs_le]; constructor <;> linarith

theorem affine_relations_chart_gluing (h : CubicSplittingHeightData T s m) (β : G.FilteredNilpotentGenerators T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    EtaleSolution.AffineRelationSystem T m (G.RationalUltrascale.compact_chart_density_gluing (V := WittCoordinateLift T) T.dep β α) ∧ EtaleSolution.FunctionFieldFrameBounds T (G.RationalUltrascale.compact_chart_density_gluing (V := WittCoordinateLift T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold EtaleSolution.AffineRelationSystem
  refine ⟨fun β' => ⟨single_one_le_one β β', single_one_le_one β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.FilteredNilpotentGenerators T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact half_mul_le_one_1

theorem single_generator_relation_and_frame_bounds (h : CubicSplittingHeightData T s m) (β : G.FilteredNilpotentGenerators T.dep) :
    EtaleSolution.AffineRelationSystem T m (⟨0, 0, Pi.single β 1, 0⟩ : EtaleSolution T) ∧ EtaleSolution.FunctionFieldFrameBounds T (⟨0, 0, Pi.single β 1, 0⟩ : EtaleSolution T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold EtaleSolution.AffineRelationSystem
  refine ⟨fun β' => ⟨zero_le_one, single_one_le_one β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.FilteredNilpotentGenerators T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact half_mul_le_one_1
  · have := card_mul_le_mul_cube h
    have := one_le_log_norm_discr_sum h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem affine_relations_mean_square (h : CubicSplittingHeightData T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (h_loc_10146 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    EtaleSolution.AffineRelationSystem T m (G.RationalUltrascale.mat_100 (V := WittCoordinateLift T) T.dep s ω γ) ∧ EtaleSolution.FunctionFieldFrameBounds T (G.RationalUltrascale.mat_100 (V := WittCoordinateLift T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold EtaleSolution.AffineRelationSystem
  obtain ⟨l, hl⟩ := h_loc_10146
  obtain ⟨β, hβ⟩ := periodic_relation_of_coefficients h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  rw [hβ]
  exact hl

theorem affine_relations_matrix_approximation (h : CubicSplittingHeightData T s m) {y : WittCoordinateLift T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (h_ne_zero_1249 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    EtaleSolution.AffineRelationSystem T m (G.RationalUltrascale.mab_100 (V := WittCoordinateLift T) T.dep s y U θ) := by
  unfold EtaleSolution.AffineRelationSystem
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := periodic_relation_of_coefficients h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, abs_weighted_difference_le_two_mul_cube h U h_ne_zero_1249 (hθ.trans hk), hy⟩
  · show (if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact half_mul_le_one_1

theorem positive_depth_lattice_bound (h : CubicSplittingHeightData T s m) :
    (G.RationalUltrascale.M (V := WittCoordinateLift T) T.dep s).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a) := by
  have h_le_2305 : ∀ β, (G.RationalUltrascale.generator_lattice_pairs (V := WittCoordinateLift T) T.dep s β).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a) :=
    fun β => ⟨affine_relations_chart_gluing h β (abs_cubic_coefficient_le h), single_generator_relation_and_frame_bounds h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := periodic_relation_of_coefficients h.wf l
  have eva_108 : (Finset.univ : Finset (G.FilteredNilpotentGenerators T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.RationalUltrascale.M
  split
  · rename_i he
    exact absurd he eva_108
  · exact (BoundedLatticePairs.box_parametrization_cons_iff ..).2 ⟨h_le_2305 _, List.forall_mem_map.2 fun β _ => h_le_2305 β⟩

theorem polynomial_atlas_of_bounded_adjoint (h : CubicSplittingHeightData T s m) :
    (G.RationalUltrascale.Pol_101 (V := WittCoordinateLift T) T.dep s).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨positive_depth_lattice_bound h, (BoundedLatticePairs.box_principle_fold ..).2 ⟨affine_relations_mean_square h (fun _ => le_rfl) ⟨l, half_mul_le_one_1⟩
    (abs_mul_height_le_cubic h zero_le_one (one_le_log_norm_discr_sum h)), List.forall_mem_map.2 fun β _ => affine_relations_chart_gluing h β (abs_shifted_sum_le_two_mul_cube h)⟩⟩

end FinsetEnumeration_1

open FinsetEnumeration_1

theorem prime_modular_finset : finite_list_hypothesis := fun _ _ _ h => ⟨positive_depth_lattice_bound h, polynomial_atlas_of_bounded_adjoint h⟩

theorem prime_residue_principle : finite_enumeration_condition := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : EtaleSolution T, EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a → EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have h_le_4752 : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨BoundedLatticePairs.box_parametrization_principle.mono hfix (positive_depth_lattice_bound h), ⟨affine_relations_matrix_approximation h h_le_4752.1.1 h_le_4752.1.2.1 h_le_4752.1.2.2 (fun _ => h_le_4752.2), rfl⟩⟩,
      BoundedLatticePairs.box_parametrization_principle.mono hfix (polynomial_atlas_of_bounded_adjoint h)⟩
  | c ω γ =>
    have h_le_4752 : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨BoundedLatticePairs.box_parametrization_principle.mono hfix (positive_depth_lattice_bound h), hfix _ (affine_relations_mean_square h h_le_4752.1 h_le_4752.2.1
      (abs_mul_height_le_cubic h h_le_4752.2.2.1 (h_le_4752.2.2.2.trans hk)))⟩, BoundedLatticePairs.box_parametrization_principle.mono hfix (polynomial_atlas_of_bounded_adjoint h)⟩

theorem finite_configuration_criterion : list_partition_condition := by
  intro T s m h z U θ h_loc_2816
  have h_loc_12685 : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := h_loc_2816
  have hfix : ∀ a : EtaleSolution T, EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a → EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨BoundedLatticePairs.box_parametrization_principle.mono hfix (positive_depth_lattice_bound h),
    ⟨affine_relations_matrix_approximation h h_loc_12685.1 h_loc_12685.2.1 h_loc_12685.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, BoundedLatticePairs.box_parametrization_principle.mono hfix (polynomial_atlas_of_bounded_adjoint h)⟩

end w_arith.E.PrimeListAlgorithms
