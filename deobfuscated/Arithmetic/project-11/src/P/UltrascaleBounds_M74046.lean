import P.ValuationComparisonOfLinearForms_M97351
import P.ScaleJPos_M93290

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem residue_index_le {l : ι} (hτ : τ l ≤ 1) : residue_index_1 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem residue_index_bounds (hs : BoundedGeneratorDepths K dep τ) (l : ι) :
    1 ≤ residue_index_1 K τ l ∧ residue_index_1 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ residue_index_1 K τ l ∧ residue_index_1 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, residue_index_le (hs.tau_le_one l), ?_, ?_⟩ <;>
    simp only [residue_index_1, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem scaled_filtration_succ (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    scaled_filtration_equivariant_le K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [scaled_filtration_equivariant_le, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem generator_index_injective {β β' : FilteredNilpotentGenerators dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : scaled_filtration_equivariant_le K dep β i = scaled_filtration_equivariant_le K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [scaled_filtration_equivariant_le] using he
  · simp [scaled_filtration_equivariant_le] at he
  · simp [scaled_filtration_equivariant_le] at he
  · rw [scaled_filtration_succ β (by omega), scaled_filtration_succ β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem scaled_index_ne_true (β β' : FilteredNilpotentGenerators dep) (i : ℕ) : scaled_filtration_equivariant_le K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [scaled_filtration_equivariant_le]

omit [DecidableEq ι] [Fintype ι] in
theorem scaled_filtration_succ_eq_inl (x : prime_residue_space_1 K dep) : scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  scaled_filtration_succ x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem tagged_coordinate_weight_eq (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep β i) = K.scale_parameter + i * K.prime_sum_constant_3 := by
  cases i with
  | zero => simp [scaled_filtration_equivariant_le, tagged_coordinate_weight]
  | succ i =>
    rw [scaled_filtration_succ β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem coordinate_pair_weight_eq (hs : BoundedGeneratorDepths K dep τ) (β : FilteredNilpotentGenerators dep) {i : ℕ}
    (hi : i ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (j : Fin n) :
    generator_weight_entry K dep τ (scaled_filtration_equivariant_le K dep β i, j) = coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [scaled_filtration_succ β (Nat.le_of_succ_le_succ (hi.trans (residue_index_le (hs.tau_le_one _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem lift_weight_coordinate_false (hτ : ∀ l, τ l ≤ 1) (β : FilteredNilpotentGenerators dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1 ∧
      lift_weight_coordinate K dep τ (β, false) = .inl (β, i) := by
  have h := residue_index_le (K := K) (hτ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, scaled_filtration_succ β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem lift_weight_coordinate_true (β : FilteredNilpotentGenerators dep) :
    lift_weight_coordinate K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem generator_matrix_coordinate_formula (hs : BoundedGeneratorDepths K dep τ) (β : FilteredNilpotentGenerators dep) (j : Fin n) :
    extend_weight_by_zero K dep τ (lift_weight_coordinate K dep τ (β, false), j) =
      coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j := by
  obtain ⟨i, hi, hf⟩ := lift_weight_coordinate_false (K := K) hs.tau_le_one β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem coordinate_pair_weight_bound {o : ℕ} (ho : o < n) (i : ℕ) :
    (coordinate_pair_weight (n := n) o i : Fin n → ℝ≥0) = transition_weight ⟨o, ho⟩ i := by
  funext j
  unfold coordinate_pair_weight transition_weight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem coordinate_pair_weight_condition (hs : BoundedGeneratorDepths K dep τ) (β : FilteredNilpotentGenerators dep) (i : ℕ) :
    weight_vector_condition (coordinate_pair_weight (n := n) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1)) (coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i) := by
  have ho : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hs.depth_bounds (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2
  rw [coordinate_pair_weight_bound ho, coordinate_pair_weight_bound ho]
  exact transition_weight_succ_1 _ i

omit [DecidableEq ι] in
theorem lift_weight_coordinate_injective (hs : BoundedGeneratorDepths K dep τ) : Function.Injective (lift_weight_coordinate K dep τ) := by
  have hr := fun l => residue_index_le (K := K) (hs.tau_le_one l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(generator_index_injective (hr _) (hr _) h).1]
  · exact (scaled_index_ne_true β β' (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h).elim
  · exact (scaled_index_ne_true β' β (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β')) h.symm).elim
  · simp only [lift_weight_coordinate_true, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem lift_weight_spec (ω : ι → ℝ≥0) :
    (∀ α j, extended_filtration_weight K dep τ ω (lift_weight_coordinate K dep τ α, j) = normalized_weight_family K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (lift_weight_coordinate K dep τ) → extended_filtration_weight K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem prime_and_weight_card_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) :
    Fintype.card (residue_data K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (prime_residue_space_1 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (NormalizedWeightCoordinates dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.hundred_mul_pow_le_pow_1 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (FilteredNilpotentGenerators dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.card_filtered_generators_le h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [residue_data, prime_residue_space_1, NormalizedWeightCoordinates, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (FilteredNilpotentGenerators dep))]

omit [DecidableEq ι] in
theorem coordinate_card_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) :
    Fintype.card (residue_data K dep) ≤ K.Q ^ 15 ∧ Fintype.card (prime_residue_space_1 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := prime_and_weight_card_bounds h hs
  have h_lt_190 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.hundred_le_Q])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans h_lt_190, h2.trans h_lt_190, h3.trans h_lt_190⟩

omit [DecidableEq ι] [Fintype ι] in
theorem tagged_coordinate_size_and_weight (h : K.LargeParameterBounds) (x : residue_data K dep) :
    tagged_coordinate_weight K dep x ∈ K.level.sizes ∧ K.measure_condition_3 ≤ tagged_coordinate_weight K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.degree_cost_le_iterate
  have blo_104 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.scale_j_pos.le (h.q_pow_pos 12).le
  have h_le_2645 : K.measure_condition_3 ≤ K.scale_parameter := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.approximation_mem.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.prime_sum_constant_3 :=
      mul_nonneg (Nat.cast_nonneg _) h.prime_sum_constant_pos.le
    exact h_le_2645.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, h_le_2645⟩
    simpa [tagged_coordinate_weight] using h.approximation_mem.2 0 (Nat.zero_le _)
  · exact ⟨h.approximation_mem.1, le_rfl⟩

private theorem coordinate_pair_weight_le (o i : ℕ) (j : Fin n) :
    (coordinate_pair_weight o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold coordinate_pair_weight
  split_ifs <;> simp

private theorem sum_coordinate_pair_weight_le (o i : ℕ) : ∑ j : Fin n, (coordinate_pair_weight o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (coordinate_pair_weight o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => coordinate_pair_weight_le o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem sum_coordinate_pair_weight_le_1 (h : K.LargeParameterBounds) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (coordinate_pair_weight o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_coordinate_pair_weight_le (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.scale_pow_mono (i := 1) (j := 13) (by norm_num)
  linarith [h.nat_cast_le_parameter, h.one_le_scale_pow_1 13]

private theorem sum_prod_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_coordinate_weights_le (h : K.LargeParameterBounds) (y : prime_residue_space_1 K dep) :
    ∑ j, (coordinate_radius K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain y.1)
  · simpa only [coordinate_radius, hc, ↓reduceIte] using
      sum_coordinate_pair_weight_le_1 h (Nat.succ_le_of_lt y.2.2)
  · simp [coordinate_radius, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_residue_coordinate_weights_le (h : K.LargeParameterBounds) (x : residue_data K dep) :
    ∑ j, (generator_weight_entry K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact sum_coordinate_weights_le h y
  · exact sum_coordinate_pair_weight_le_1 h (Nat.zero_le _)
  · simp [generator_weight_entry]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_scaled_coordinate_weights_le (h : K.LargeParameterBounds) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : NormalizedWeightCoordinates dep) : ∑ j, (normalized_weight_family K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [normalized_weight_family]
  · by_cases hc : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    · simpa only [normalized_weight_family, hc, ↓reduceIte] using
        sum_coordinate_pair_weight_le_1 h (residue_index_le (hτ _))
    · simp [normalized_weight_family, hc]

private theorem ultrascale_bounds (h : K.LargeParameterBounds) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.hundred_le_q]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem row_and_column_sum_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) :
    ∑ x, (coordinate_radius K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (generator_weight_entry K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (normalized_weight_family K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := prime_and_weight_card_bounds h hs
  exact ⟨(sum_prod_le_card_mul _ _ (sum_coordinate_weights_le h)).trans (ultrascale_bounds h hY),
    (sum_prod_le_card_mul _ _ (sum_residue_coordinate_weights_le h)).trans (ultrascale_bounds h hI),
    fun ω => (sum_prod_le_card_mul _ _ (sum_scaled_coordinate_weights_le h hs.tau_le_one ω)).trans
      (ultrascale_bounds h hN)⟩

private theorem residue_pair_evaluation_eq (y : ι → ℤ) (v : residue_data K dep → ℤ) (β : FilteredNilpotentGenerators dep) :
    translate_residue_function K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, true)) := by
  simp [translate_residue_function, weighted_incidence_update]

theorem lift_weight_coordinate_mem_adjoin (hs : BoundedGeneratorDepths K dep τ) (z : ι → ℤ)
    (v : residue_data K dep → ℤ) :
    residue_parameter_index_perm K dep τ z v ∘ lift_weight_coordinate K dep τ = G.exists_fraction_of_adjoin_eq dep z (v ∘ lift_weight_coordinate K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : FilteredNilpotentGenerators dep, lift_weight_coordinate K dep τ (b, false) = lift_weight_coordinate K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using lift_weight_coordinate_injective hs h, fun h => h ▸ rfl⟩
    simp [residue_parameter_index_perm, weighted_incidence_update, hinj, G.exists_fraction_of_adjoin_eq]
  · have eva_108 : ∀ b : FilteredNilpotentGenerators dep, lift_weight_coordinate K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := lift_weight_coordinate_false (K := K) hs.tau_le_one b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [residue_parameter_index_perm, weighted_incidence_update, G.exists_fraction_of_adjoin_eq, eva_108]

theorem extension_apply_left (y : ι → ℤ) (v : residue_data K dep → ℤ) (x : prime_residue_space_1 K dep) :
    translate_residue_function K dep y v (.inl x) = v (.inl x) := by
  simp [translate_residue_function, weighted_incidence_update]

theorem truncated_transform_comp_lift (hs : BoundedGeneratorDepths K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : residue_data K dep → ℤ) :
    truncated_geometric_transform K dep τ u (translate_residue_function K dep y v) ∘ lift_weight_coordinate K dep τ =
      G.exists_fraction_of_adjoin_eq dep (fun l => y l * u ^ residue_index_1 K τ l) (truncated_geometric_transform K dep τ u v ∘ lift_weight_coordinate K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := lift_weight_coordinate_false (K := K) hs.tau_le_one β
    simp only [Function.comp_apply, G.exists_fraction_of_adjoin_eq, smul_eq_mul, hb, lift_weight_coordinate_true, truncated_geometric_transform, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', scaled_filtration_equivariant_le, extension_apply_left, residue_pair_evaluation_eq, Nat.sub_zero]
    ring
  · simp [truncated_geometric_transform, translate_residue_function, weighted_incidence_update, G.exists_fraction_of_adjoin_eq]

omit [DecidableEq ι] in
theorem paired_generator_evaluation (hs : BoundedGeneratorDepths K dep τ) (u : ℤ) (β : FilteredNilpotentGenerators dep) :
    ∃ f : (prime_residue_space_1 K dep → ℤ) → ℤ, ∀ v, truncated_geometric_transform K dep τ u v (lift_weight_coordinate K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := lift_weight_coordinate_false (K := K) hs.tau_le_one β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, truncated_geometric_transform, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', scaled_filtration_equivariant_le, Nat.sub_zero,
    Function.comp_apply]

end ExplicitBounds_1.RationalUltrascale
