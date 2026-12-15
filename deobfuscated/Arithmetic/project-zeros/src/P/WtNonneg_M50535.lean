module

public import P.SumExpSubExp_M36977
public import P.MeasurableIntervalConcatenation_M16817
public import P.CommuteOrBoundedCommonMultiple_M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound.OrthogonalIdempotentDecomposition_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound.FiniteExponentialSum

theorem wt_nonneg (P : RootEnumerationCertificate) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ RootEnumerationCertificate.wt P η m k₀ k₁ := by
  unfold RootEnumerationCertificate.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem refined_weight_le_mass (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (hη : 0 < η)
    (complex_coordinates : η ≤ 1 / 100) (m : ℕ) : RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation g) η m 0 (integer_scale_cutoff β₀ η) ≤ m := by
  set T := integer_scale_cutoff β₀ η with h_arg_14208
  have adj_101 : 0 ≤ T := by
    rw [h_arg_14208, integer_scale_cutoff]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have h_le_209 : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [h_arg_14208, integer_scale_cutoff]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (h_le_209.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold RootEnumerationCertificate.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (RootEnumerationCertificate.exists_refined_invariant_approximation g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (RootEnumerationCertificate.exists_refined_invariant_approximation g j k : ℝ) ≤ 1 := by
          unfold RootEnumerationCertificate.exists_refined_invariant_approximation; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (RootEnumerationCertificate.exists_refined_invariant_approximation g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_exp_sub_exp η T adj_101]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem refined_weight_scale_estimate {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₀ η), (g k : ℝ) ≤ RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation g) η m 0 (integer_scale_cutoff β₀ η) := by
  unfold RootEnumerationCertificate.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have matrix_comparison_of_local_data : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have h_loc_18314 : ∑ j ∈ Finset.range m, (RootEnumerationCertificate.exists_refined_invariant_approximation g j k : ℝ) = g k := by
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, h_loc_18314, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_exp_step_sub hη.le matrix_comparison_of_local_data) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_dyadic_index_bound {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t))
    (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (hη : 0 < η) (h_loc_7175 : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) η n 0 (integer_scale_cutoff β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (commute_or_bounded_common_multiple n + 1) * (4 * n) ≤
      ∑ ν : Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile (n := n) (M := M) f g) (extended_index_family (n := n) (M := M) f g η x) τ ν τ')) η n 0 (integer_scale_cutoff β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have h_le_2750 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact h_loc_7175
  have hr : commute_or_bounded_common_multiple n = 50 * n := rfl
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((h_mem_156 β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) η n 0 (integer_scale_cutoff β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (commute_or_bounded_common_multiple n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (integer_scale_cutoff β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have h_ne_zero_1097 : ∀ t : Fin (field_extension_bound_1 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation
      (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile (n := n) (M := M) f g) (extended_index_family (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (integer_scale_cutoff β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g)).symm t).1 := by
    intro t
    classical
    simp only [ExtendedRiemannHypothesis_1.extend_galois_weights]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', zero_approximation_eq_zero]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (extension_degree_bound_in_four_parameters N n M g)) (b : Bool),
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extended_index_family (n := n) (M := M) f g η x t b)) η n 0 (integer_scale_cutoff β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (extension_degree_bound_in_four_parameters N n M g), ∑ τ' : L ≃ₐ[ℚ] L, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation
      (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile (n := n) (M := M) f g) (extended_index_family (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (integer_scale_cutoff β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1 := by
    intro t
    classical
    simp only [ExtendedRiemannHypothesis_1.extend_galois_weights, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have eva_108 : τ' ≠ τ := by simpa using hτ'
      simp [eva_108]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have h_loc_13388 : ∀ y : (Fin N × Fin n × Fin M) × extension_index_1 n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := coordinate_weight_slice_bound f h_mem_156 h_loc_4690 one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have h_le_3296 := indexed_coordinate_slice_estimate f h_mem_156 h_loc_4690 one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have h_loc_3705 : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact discretized_profile_comparison (fun k => discretized_approximation_le _ hη _ k) hη.le _ _ _
    have h_le_3344 : Q β (Fin.rev i) α = 0 := by
      rw [hQ, h_le_3296, show discretized_profile (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (discretized_profile_zero hη _),
        zero_approximation_eq_zero]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [h_le_3344, mul_zero, add_zero]
    exact h_loc_3705
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile (n := n) (M := M) f g) (extended_index_family (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (integer_scale_cutoff β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => h_ne_zero_1097 t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (field_extension_bound_1 N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × extension_index_1 n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (extension_degree_bound_in_four_parameters N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × indexed_field_data n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × extension_index_1 n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × indexed_field_data n g, G y.1 y.2.1 := by
      have spe_100 : ∀ β, ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), G β p =
          ∑ p : extension_index_1 n g, G β p.1 + ∑ p : indexed_field_data n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => spe_100 β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : extension_index_1 n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : indexed_field_data n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => h_loc_13388 y) le_rfl
  have hB : ∀ β, ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have h_loc_12697 : ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_12697, hsplit, Nat.cast_sub exists_normalized_moment_derivative]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      profile_scale (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have exists_bounded_automorphy_factor_1 := scale_coordinate_estimate f h_mem_156 h_loc_4690 one_pos hη hr hn β i hD h_le_2750 ⌈x⌉₊ hm
    have mat_106 : ∀ α ∈ Finset.range (2 ^ g), RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice (2 ^ g) (64 * n)
        (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (integer_scale_cutoff β₀ η) = Q β i α := by
      intro α _
      have hw := (integer_count_scale_estimate f h_mem_156 h_loc_4690 one_pos hη hr hn β i hD h_le_2750 2 ⌈x⌉₊ hm).2 α
      rw [hQ, weighted_interval_sum_eq _ _ (fun k => (hw.1 k).trans hm), weighted_interval_sum_eq _ _ hw.1]
    rw [Finset.sum_congr rfl mat_106] at exists_bounded_automorphy_factor_1
    linarith
  have h_loc_3578 : ∀ β : Fin N × Fin n × Fin M, ∀ j k', RootEnumerationCertificate.exists_refined_invariant_approximation (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (h_mem_156 β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (coordinate_weight_family f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, weighted_interval_sum_eq _ _ (hfb β), ← weighted_interval_sum_eq _ _ (fun k => (hfb β k).trans hm)]
    exact concatenated_weight_eq_cutoff _ one_pos hη hβ₀ ⌈x⌉₊ (h_loc_3578 β)
  have h_loc_8719 : ∀ β, ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range (2 ^ g), profile_scale (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) * W β +
        (commute_or_bounded_common_multiple n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold profile_scale
    rw [sum_rotate_three, Finset.sum_congr rfl fun j _ => sum_indexed_slices f h_mem_156 hn h_loc_4690 hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range (2 ^ g), profile_scale (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) + (commute_or_bounded_common_multiple n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => h_loc_8719 β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have h_loc_16862 : (∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) = ((commute_or_bounded_common_multiple n * (commute_or_bounded_common_multiple n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => commute_or_bounded_common_multiple n - i) (commute_or_bounded_common_multiple n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (commute_or_bounded_common_multiple n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range (2 ^ g), profile_scale (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((commute_or_bounded_common_multiple n + 1) * (4 * n)) ≤ ∑ p : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (commute_or_bounded_common_multiple n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 has_matrix_derivative_at_ratio
    push_cast at h3 ⊢
    linarith
  have h_loc_7833 : (∑ β : Fin N × Fin n × Fin M, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) η n 0 (integer_scale_cutoff β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [h_loc_7833]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, h_loc_16862, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold extension_degree_bound_in_two_parameters
  push_cast
  ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
