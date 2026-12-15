import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_ideal_inequality_condition

open ComplexArithmetic.K is_dependent_over_set

variable {g g' G : ℕ}

theorem span_range_eq_top : Submodule.span ℝ (Set.range (chain_of_injective_reindexing : auxiliary_index_type (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have wed_100 : v = ∑ i, (v.1 i • chain_of_injective_reindexing ((Pi.single i 1, 0) : auxiliary_index_type (Fin g)) +
      v.2 i • chain_of_injective_reindexing ((0, Pi.single i 1) : auxiliary_index_type (Fin g))) := by
    ext j <;> simp [chain_of_injective_reindexing, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [wed_100]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def quotient_chart_hom {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] auxiliary_index_type (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem quotient_smul_chain {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : auxiliary_index_type (Fin n)) :
    quotient_chart_hom π (r • chain_of_injective_reindexing q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem quotient_chart_pairing {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (period_lattice_pairing_1 : auxiliary_index_type (Fin n) →ₗ[ℚ] auxiliary_index_type (Fin m))
    (monomial_parameter_count_condition : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, monomial_parameter_count_condition (chain_of_injective_reindexing a) = chain_of_injective_reindexing (period_lattice_pairing_1 a)) (v : V (Fin n)) :
    quotient_chart_hom π (monomial_parameter_count_condition v) = period_lattice_pairing_1 (quotient_chart_hom π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (chain_of_injective_reindexing : auxiliary_index_type (Fin n) → V (Fin n))),
      ∀ r : ℝ, quotient_chart_hom π (monomial_parameter_count_condition (r • u)) = period_lattice_pairing_1 (quotient_chart_hom π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [monomial_parameter_count_condition.map_smul, hT, quotient_smul_chain, quotient_smul_chain, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [span_range_eq_top]; exact Submodule.mem_top) 1

theorem rational_linear_extension (h_arg_11391 : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin G)) (h_loc_22140 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_loc_22140 (chain_of_injective_reindexing a) = chain_of_injective_reindexing (h_arg_11391 a)) (φQ : auxiliary_index_type (Fin g') →ₗ[ℚ] auxiliary_index_type (Fin G)) (h_loc_19915 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_loc_19915 (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φQ a)) (w : auxiliary_index_type (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : h_loc_22140 x - h_loc_19915 y = chain_of_injective_reindexing w) : ∃ x₀ y₀, h_arg_11391 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨quotient_chart_hom π x, quotient_chart_hom π y, ?_⟩
  rw [← quotient_chart_pairing π h_arg_11391 h_loc_22140 hψ, ← quotient_chart_pairing π φQ h_loc_19915 hφ, ← map_sub, h, ← one_smul ℝ (chain_of_injective_reindexing w),
    quotient_smul_chain, h1, one_smul]

theorem rational_linear_map_compatibility (h_arg_11391 : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin G)) (h_loc_22140 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_loc_22140 (chain_of_injective_reindexing a) = chain_of_injective_reindexing (h_arg_11391 a)) (φQ : auxiliary_index_type (Fin g') →ₗ[ℚ] auxiliary_index_type (Fin G)) (h_loc_19915 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_loc_19915 (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : h_loc_22140 x = h_loc_19915 y) :
    x ∈ Submodule.span ℝ (chain_of_injective_reindexing '' ((LinearMap.range φQ).comap h_arg_11391 : Set (auxiliary_index_type (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, quotient_chart_hom (B.coord b) x ∈ (LinearMap.range φQ).comap h_arg_11391 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨quotient_chart_hom (B.coord b) y, by
      rw [← quotient_chart_pairing _ φQ h_loc_19915 hφ, ← h, quotient_chart_pairing _ h_arg_11391 h_loc_22140 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • chain_of_injective_reindexing (quotient_chart_hom (B.coord b) x) := by
    ext j
    · simpa [quotient_chart_hom, chain_of_injective_reindexing, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [quotient_chart_hom, chain_of_injective_reindexing, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_ideal_inequality_condition
