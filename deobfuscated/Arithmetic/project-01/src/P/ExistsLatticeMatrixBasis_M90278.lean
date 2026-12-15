import P.InvariantPairApproximation_M88224
import P.PrimitiveRootIffExistsEmbedding_M07807

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Eff_100 finite_place_sum.K

theorem exists_computable_theta_bounds : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → Alg_100) (y : ℕ → Alg_100)
    (ζ : Alg_100) (e : Alg_100 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (polynomial_complexity_bound (N * M) g (stage_size_1 M g j) (stage_degree M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), Adj_101 Ω ∧ κ ≠ 0 ∧ ∀ (l : FiniteRelationWitnesses (Fin g) (N * M)) (b : FiniteRelationWitnesses (Fin g) N),
        exi_109 N Ω (torsion_card_le_degree_pow M (up l)) b = κ * e (W (relation_index_1 l) (relation_index_1 b))) ↔
      ((CoordinateComplexityBounds fun b => y (reindex_sigma_of_admissible g M b) ≠ 0) ∧ BlockNormalFormConditions ζ (D (g + M)) (T (g + M)) fun b => y (reindex_sigma_of_admissible g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, integral_weight_bound g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := scalar_extension_size_bound
  obtain ⟨A, hA, -, dist_mean_fixed_projection⟩ := DifferentialGeneratingSystem.theta_row_relation_bound
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_loc_9582 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : FiniteRelationWitnesses (Fin g) M) : EvenAutomorphicFunctionConditions Ω (is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three c)) = theta_coefficient M Ω c :=
    congrArg _ (by ext <;> simp [field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
  have rule {κ} (infinite_place_bounds_1 : κ ≠ 0) (L B) :
      integral_weight_bound g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ integral_weight_bound g N M ζ W L B := by
    simp only [integral_weight_bound]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_bounds_1, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinite_place_bounds_1, w⟩ => ?_, fun ⟨⟨exists_integral_regular_representation, exists_polynomial_relations_of_integral⟩, w⟩ => ?_⟩
  · have col (r : FiniteRelationWitnesses (Fin g) M) : theta_coefficient M Ω r = κ * e (W (polynomial_complexity_bound (N * M) g (stage_size_1 M g (relation_index_1 r))
        (stage_degree M g (relation_index_1 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, show field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) N) = 0 by ext <;> simp [field_range_le_of_ratios_generate], ← complexity_eq_relation_index (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (relation_index_spec r),
        ← complexity_eq_relation_index (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (EvenAutomorphicFunctionConditions Ω) (integral_generator_mod_prime r)).trans (.trans (b := EvenAutomorphicFunctionConditions Ω (torsion_card_le_degree_pow M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, polynomial_complexity_bound, ex] using this
    have v (r : FiniteRelationWitnesses (Fin g) M) : EvenAutomorphicFunctionConditions Ω (is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three r)) = κ * e (y (reindex_sigma_of_admissible g M r)) := by
      rw [val, hy _ (reindex_sigma_of_admissible g M r).2]
      exact col r
    refine ⟨⟨fun b => (DifferentialGeneratingSystem.automorphic_norm_ne_zero_2 (h_loc_9582.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := dist_mean_fixed_projection g M l (.trans (by decide) (h_loc_9582.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, finite_place_sum.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [DifferentialGeneratingSystem.integral_field_realization_norm_of_coords, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_bounds_1))
    · obtain ⟨l, hl⟩ := (reindex_sigma_of_admissible g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (reindex_sigma_of_admissible g N).surjective ⟨B, hB⟩
      obtain rfl : relation_index_1 l = L := congrArg Fin.val hl
      obtain rfl : relation_index_1 b = B := congrArg Fin.val hb
      exact (rule infinite_place_bounds_1 _ _).1 (z ▸ (theta_relation_of_dvd_level hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinite_place_bounds_1, h, v⟩ := null g M Alg_100 e ζ z (h_loc_9582.trans hM) M₀ _ exists_integral_regular_representation fun l le x hx => exists_polynomial_relations_of_integral l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinite_place_bounds_1, fun l b => (theta_relation_of_dvd_level (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (reindex_sigma_of_admissible g M r).2)))) l b).1 (z ▸ (rule infinite_place_bounds_1 _ _).2 (w _ (reindex_sigma_of_admissible g _ l).2 _ (reindex_sigma_of_admissible g _ b).2))⟩

theorem relation_witness_matrix_condition.exists_lattice_matrix_basis {ζ : Alg_100} {g N M : ℕ} {w : FiniteRelationWitnesses (Fin g) (N * M) → FiniteRelationWitnesses (Fin g) N → Alg_100}
    (h : relation_witness_matrix_condition ζ (M := M) w) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ N) (hM : N ∣ M) {e : Alg_100 →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), Adj_101 Ω ∧ κ ≠ 0 ∧ ∀ l b, exi_109 N Ω (torsion_card_le_degree_pow M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := exists_computable_theta_bounds
  obtain ⟨e', Ω, κ, lie_bracket_eq_zero_of_ne, k⟩ := h
  have inj (s : ℕ) : Function.Injective (relation_index_1 : FiniteRelationWitnesses (Fin g) s → ℕ) :=
    Fin.val_injective.comp (reindex_sigma_of_admissible g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → Alg_100, ∀ l b, w l b = W (relation_index_1 l) (relation_index_1 b) :=
    ⟨Function.extend relation_index_1 (fun l => Function.extend relation_index_1 (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_loc_9582 hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ h_loc_9582 hM lie_bracket_eq_zero_of_ne fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end NumberFieldEmbeddings_1
