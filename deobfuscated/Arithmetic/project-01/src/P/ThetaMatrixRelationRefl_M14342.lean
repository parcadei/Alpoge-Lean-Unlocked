import P.NumberFieldCountingEstimate_M11919
import P.ThetaCoefficientNeZero_M86088
import P.ExistsFinsetCoveringComplexRoots_M60084

namespace NumberFieldEmbeddings_1

open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem theta_matrix_relation_refl {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : period_matrix_relation_1 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

theorem computable_finset_of_list (h : finite_height_condition_1) : computably_bounded_lattice_representatives := fun b => by
  classical
  obtain ⟨H, _, hH, -, h⟩ := h b
  obtain ⟨Q, hQ, q⟩ := log_height_le_of_orbit_approximation
  obtain ⟨M, M₀, h_loc_9582, level⟩ : ∃ M ≠ 0, 8 ∣ M ∧ ∀ g ≤ b, differential_dimension_bound g ∣ M :=
    ⟨8 * ∏ g ∈ Finset.Iic b, differential_dimension_bound g, by unfold differential_dimension_bound; positivity, dvd_mul_right _ _,
      fun g l => (Finset.dvd_prod_of_mem _ (Finset.mem_Iic.2 l)).mul_left _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  have := computable_number_field_degree_bound
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧
      ∀ n, number_field_degree_bound_5 (b + M + (H n).factorial) + H n + (b + b + 1 + M) = Y n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (W (3 ^ (Q (Y n) + Y n)) + 1) ^ (M ^ b * M ^ b * (M ^ b * M ^ b)) * 2 ^ (H n).factorial ^ (b + b),
    by fun_prop, fun n => ?_⟩
  have k₀ := (H n).factorial_ne_zero
  choose S c m using fun g l => list_length_sum_bound M₀ h_loc_9582 (level g l) (3 ^ (Q (Y n) + Y n))
  choose T c' m' using fun g => finite_period_subgroups (g := g) k₀
  refine ⟨fun g => if l : g ≤ b then (S g l).biUnion (T g) else ∅, fun g => ?_,
    fun K _ A σ U t u hb hA hK good x => ?_⟩
  · beta_reduce
    split_ifs with l
    · have := M₀.bot_lt
      have := k₀.bot_lt
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' g Ω).trans (Nat.mul_le_mul ((w _ ▸ c g l).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)))
        (Nat.pow_le_pow_right two_pos ?_)) <;> gcongr <;> assumption
    · exact Nat.zero_le _
  obtain ⟨Ω, N, h_mem_2487, hN, ker, exp, low, -⟩ := h n K A σ U t u hb hA hK good x
  obtain ⟨P, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := b + M + (H n).factorial) (hb.trans (by omega))
    (by omega) M₀ (by omega) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  rw [← eq] at ker exp low
  replace deg : finrank ℚ L ≤ Y n := y n ▸ le_add_right (le_add_right (le_add_right deg))
  obtain ⟨Ω, mem, φ, hφ⟩ := m _ hA L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_of_log_height_le_1 ((q _ _ 1 M (Y n) L z _ (y n ▸ le_add_left (by omega)) one_ne_zero M₀ deg z.exi_130
      (low.mono (y n ▸ le_add_right le_add_self)) (theta_matrix_relation_refl _)).trans (Nat.cast_le.2 le_self_add)))
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))
  simp only [hA, dite_true]
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ _ (fun v o => ?_)
    fun v o => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (ker _ o)
  · rw [AddSubgroup.mem_comap, map_nsmul]
    exact exp _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ o))

end NumberFieldEmbeddings_1
