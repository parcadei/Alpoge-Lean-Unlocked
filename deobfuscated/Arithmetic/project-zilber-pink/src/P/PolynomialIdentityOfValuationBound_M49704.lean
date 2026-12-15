import Mathlib
import P.MatrixBoundsOfEntrywiseApprox_M34268

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open MvPolynomial Finset Filter Topology R

noncomputable section

theorem polynomial_identity_of_valuation_bound : LinearApproximation.alg_of_size_of_invariant_siegel_quot → LinearApproximation.intermediate_field_valuation_condition → prime_ideal_cover_by_polynomial_conditions → polynomial_identity_condition_5 := by
  classical
  intro al hy coordinate_bound_of_growth c K ι _ _ S e L g Λ J T P ⟨ok, hg, hT, hF, hP⟩ e1 e2 blo_104 hR ne
  obtain ⟨h_lt_382, hι, -⟩ := K.out ok
  have delta_le_initial_mul_pow_two := fun x => (al.2.2 0 0 x 0).2.2
  have binary_relation_polynomials := delta_le_initial_mul_pow_two S h_lt_382
  have n1 : 2 * e ≤ 2 ^ (2 * S + 1) := by rw [pow_succ']; omega
  have up : ∀ k, (2 * S + 1) * k + 1 ≤ S ^ 4 → 2 * (2 * e) ^ k ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S := fun k h =>
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left n1 k)).trans (by
      rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (h.trans binary_relation_polynomials))
  have mul_vec_eq_zero_of_det_ne_zero : 16 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h_lt_382
  have s2 : 16 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h_lt_382
  have s1 : 16 * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h_lt_382
  have u1 := up S (by linarith)
  have mem_subfield_of_algebraic_sequence := up (S ^ 2) (by linarith)
  have triple_sub_one_mul_eq_zero := up (S * S + S * (2 * S + 4)) (by linarith)
  have relation_idempotent_presentation : J.card ≤ S := (card_le_univ J).trans hι
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b}, a ≤ b → (2 * e) ^ a ≤ (2 * e) ^ b := Nat.pow_le_pow_right (by omega)
  have lift_residue_coordinates_2 := exists_uniform_valuation_bound_of_is_algebraic relation_idempotent_presentation
  have h_loc_12146 := exists_uniform_valuation_bound_of_is_algebraic (Nat.pow_le_pow_left relation_idempotent_presentation 2)
  have integer_index_set : 2 * e ≤ (2 * e) ^ S := Nat.le_self_pow (by omega) _
  rw [pow_add, pow_mul, pow_mul] at triple_sub_one_mul_eq_zero
  generalize (2 * e) ^ S = D at *
  obtain ⟨E, hE⟩ : ∃ E, E = D ^ S * D ^ (2 * S + 4) := ⟨_, rfl⟩
  have h_le_8336 : D ^ S ≤ E := hE ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have D1 : 1 ≤ D ^ S := Nat.pow_pos (by omega)
  choose F f1 f2 using hF
  have ex : ∀ j, j ∉ J → ∃ G : MvPolynomial ι ℝ, power_series_evaluation_condition (⊤ : Subfield ℝ) D (insert j J) G ∧ (j ∈ Λ → ∀ p ∈ P, eval p G = 0) ∧
      (j ∉ Λ → ∀ x, eval x G = x j) := fun j hj => by
    by_cases h : j ∈ Λ
    · obtain ⟨G, a, b, c, d⟩ := hR j h hj
      exact ⟨G, ⟨a, b, c, fun _ => trivial⟩, fun _ => d, fun h' => absurd h h'⟩
    · exact ⟨X j, ⟨X_ne_zero j, by rw [totalDegree_X]; omega, by simp [vars_X], fun _ => trivial⟩, fun h' => absurd h' h,
        fun _ x => eval_X j⟩
  choose! G g1 g2 lift_compatibility_of_intertwining using ex
  obtain ⟨R, Qs, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := coordinate_bound_of_growth ℝ ι S D ⊤ J G hι (by omega) (by omega) g1
  let z : (ι → ℝ) → ι → ℝ := fun x => Λ.piecewise x 0
  have map_zeta_ratio_inv_action : ∀ x, ∀ i ∈ Λ, z x i = x i := fun x i => piecewise_eq_of_mem _ _ _
  have zc : Continuous z := continuous_pi fun i => by
    by_cases h : i ∈ Λ
    exacts [by simpa [z, h] using continuous_apply i, by simpa [z, h] using continuous_const]
  have irreducibility_scalar : ∀ x p, eval (z x) (F p) = g (Λ.piecewise x p) := fun x p => by rw [f2, piecewise_idem_left]
  obtain ⟨o, -, scaled_corrections_mem_valuation_subring, ⟨p1, p2⟩, projection_eq_of_bracket_eq_zero⟩ := al.2.1 _ _ P ((univ : Finset ι).disjSum (Qs.disjSum (univ : Finset (J × (ι → Fin (E + 1))))))
    (fun p => Sum.elim (fun j => eval p (R j) = 0) (Sum.elim (fun q => q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q) fun w =>
      ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) →
        (∀ i ∈ J, x i = p i + (if i = w.1 then 1 else (w.2 i : ℕ) : ℝ) * (x w.1 - p w.1)) → x = p)) (fun p hp => by
      by_cases a1 : ∃ j, eval p (R j) = 0
      · exact a1.elim fun j h => ⟨.inl j, by simp, h⟩
      by_cases a2 : ∃ q ∈ Qs, q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q
      · exact a2.elim fun q h => ⟨.inr (.inl q), by simpa using h.1, h.2⟩
      push Not at a1 a2
      have ex : ∀ q ∈ Qs, ∃ Q, power_series_evaluation_condition (⊤ : Subfield ℝ) (D ^ (2 * S + 4)) J Q ∧ ∀ᶠ x in 𝓝 p,
          q ≤ RingHom.ker (eval (z x)) → eval (z x) (F p) = 0 → eval x Q = 0 := fun q hq => by
        by_cases h : q ≤ RingHom.ker (eval (z p))
        · obtain ⟨Q, a, b⟩ := (r2 q hq).2.2.2 D (F p) le_rfl ⟨fun e => a2 q hq h (e ▸ zero_mem q), (f1 p).trans (by omega),
            subset_univ _, fun _ => trivial⟩ (a2 q hq h)
          exact ⟨Q, b, .of_forall fun x u v => (ev_eq_of_truncate_eq b.2.2.1 fun i hi => map_zeta_ratio_inv_action x i (blo_104 hi)).symm.trans
            (sup_le u ((Ideal.span_singleton_le_iff_mem _).2 v) a)⟩
        · obtain ⟨H, a, b⟩ := SetLike.not_le_iff_exists.1 h
          exact ⟨1, ⟨one_ne_zero, by simp, by simp, fun _ => trivial⟩,
            (((continuous_eval H).comp zc).continuousAt.eventually_ne b).mono fun x n u => absurd (u a) n⟩
      choose! Q bracket_quadratic_form_le definable_formula_exists_arrays using ex
      have v : (∏ q ∈ Qs, Q q).vars ⊆ J := (vars_prod _).trans (biUnion_subset.2 fun q hq => (bracket_quadratic_form_le q hq).2.2.1)
      have entry_condition := prod_ne_zero_iff.2 fun q hq => (bracket_quadratic_form_le q hq).1
      have ev : ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) → (∀ i, i ∉ Λ → x i = p i) →
          eval x (∏ q ∈ Qs, Q q) = 0 := by
        filter_upwards [(eventually_all_finset Qs).2 definable_formula_exists_arrays,
          eventually_all.2 fun j => (continuous_eval (R j)).continuousAt.eventually_ne (a1 j)] with x a b symmetric_shear_conjugation c d
        obtain ⟨q, hq, le⟩ := (add_le_mul_add_div _ (RingHom.ker_isPrime (eval (z x))) fun j hj => by
          by_cases h : j ∈ Λ
          · exact (ev_eq_of_truncate_eq (g1 j hj).2.2.1 fun i hi => map_zeta_ratio_inv_action x i (insert_subset h blo_104 hi)).trans (c j h hj)
          · exact (lift_compatibility_of_intertwining j hj h _).trans (piecewise_eq_of_notMem _ _ _ h)).resolve_left fun ⟨j, h⟩ =>
            b j ((ev_eq_of_truncate_eq (r1 j).1.2.2.1 fun i hi => map_zeta_ratio_inv_action x i (blo_104 hi)).symm.trans h)
        rw [map_prod]
        refine prod_eq_zero hq (a q hq le ?_)
        rw [irreducibility_scalar, ← piecewise_congr _ (fun _ _ => rfl) d, piecewise_same, symmetric_shear_conjugation]
      obtain ⟨l, hl⟩ : J.Nonempty := nonempty_iff_ne_empty.2 fun h => entry_condition (MvPolynomial.funext fun x =>
        (ev_eq_of_truncate_eq v (by simp [h])).trans ((ev.self_of_nhds (hP p hp).1 (fun j a b => g2 j b a p hp) fun _ _ => rfl).trans
          (map_zero _).symm))
      obtain ⟨u, hu⟩ := eq_zero_of_grid_vanishing entry_condition (E := E) ((totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ _
        fun q hq => (bracket_quadratic_form_le q hq).2.1).trans (hE ▸ Nat.mul_le_mul_right _ tendsto_inv_pow_at_top_zero))) p l
      have w := ((hP p hp).2.2 p hp).1
      rw [piecewise_same] at w
      exact ⟨.inr (.inr (⟨l, hl⟩, u)), by simp, exists_branched_fibers_and_pullback (w (hP p hp).1) (fun j h => (g1 j h).2.2.1) a1 (fun j => (r1 j).2) v ev hu⟩) ne
  have exists_ring_maps_with_nilpotent_images := fun a b (h : a ≤ b) => (al.2.2 a b S S).2.1 h le_rfl
  have iterate_ack_six_le_ack_eight : LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S ^ (8 * S) ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 7) S := by
    refine le_trans ?_ (exists_ring_maps_with_nilpotent_images 3 _ (by omega))
    change (2 ^ 2 ^ S) ^ _ ≤ 2 ^ 2 ^ 2 ^ S
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (delta_le_initial_mul_pow_two _ (by omega)))
    rw [pow_succ' _ 3]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero _))
  have distinguished_value_2 : (LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 7) S : ℝ) ^ 4 ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 8) S := by
    exact_mod_cast delta_le_initial_mul_pow_two _ (h_lt_382.trans (exists_ring_maps_with_nilpotent_images 0 (Λ.card + c + 7) (by omega)))
  have mixed_anticommutator_eq_scaled_delta : (1 : ℝ) ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 7) S := by exact_mod_cast le_trans (by omega) (h_lt_382.trans (exists_ring_maps_with_nilpotent_images 0 _ (by omega)))
  have h_loc_22455 : (LinearApproximation.exists_ring_maps_with_nilpotent_images (J.card + c + 2) (LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S) : ℝ) ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 7) S := by
    rw [(al.2.2 _ _ S S).1]; exact_mod_cast exists_ring_maps_with_nilpotent_images _ _ (by have := card_le_card blo_104; omega)
  have witt_places : E + 1 ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S := by omega
  replace p2 := p2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (by
    simp only [card_disjSum, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have evr_100 := (Nat.pow_le_pow_left witt_places _).trans (Nat.pow_le_pow_right (by omega) hι)
    have blm_100 := Nat.le_self_pow (n := S) (by omega) (LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : S + 1 ≤ _))
    rw [pow_succ']
    nlinarith [Nat.mul_le_mul relation_idempotent_presentation evr_100, Nat.mul_le_mul_right (LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S ^ S) (by omega : S + 2 ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S)]) iterate_ack_six_le_ack_eight))
    (Nat.cast_nonneg _))
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have T1 : 1 ≤ T ^ (8 * (S : ℝ) ^ 2 / e) := Real.one_le_rpow hT (by positivity)
  have pt : LinearApproximation.PlaneCurveAtInfinity (LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P scaled_corrections_mem_valuation_subring := ⟨p1, p2.trans (mul_le_mul_of_nonneg_right
    (((le_self_pow₀ mixed_anticommutator_eq_scaled_delta four_ne_zero).trans distinguished_value_2).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) T1)) (Nat.cast_nonneg _))⟩
  rcases o with j | q | ⟨l, u⟩
  · exact ⟨scaled_corrections_mem_valuation_subring, pt, .inl ⟨_, (r1 j).1.1, (r1 j).1.2.1, (r1 j).1.2.2.1, projection_eq_of_bracket_eq_zero⟩⟩
  · obtain ⟨p', hp⟩ : scaled_corrections_mem_valuation_subring.Nonempty := nonempty_iff_ne_empty.2 fun h => ne.card_ne_zero (by simpa [h] using p2)
    exact ⟨scaled_corrections_mem_valuation_subring, pt, .inr ⟨p', hp, fun p h => (irreducibility_scalar p' p).symm.trans ((projection_eq_of_bracket_eq_zero p' hp).1 (projection_eq_of_bracket_eq_zero p h).2)⟩⟩
  obtain ⟨BinaryPolynomial_1, ⟨a, b⟩, H, h0, h1, h2⟩ := finite_polynomial_system_estimate al hy K (S' := LinearApproximation.exists_ring_maps_with_nilpotent_images 2 S) (e := e) (N := Λ \ J) (G := G) (P := scaled_corrections_mem_valuation_subring)
    (u := fun i => u i) (E := (E + 1 : ℕ)) ok hg hT l.2 (by omega) (by omega) u1 (by omega)
    (fun j h => (g1 j (mem_sdiff.1 h).2).2.1) (fun i => by exact_mod_cast (u i).2) fun p hp => ⟨(hP p (p1 hp)).1,
      fun j h => g2 j (mem_sdiff.1 h).2 (mem_sdiff.1 h).1 p (p1 hp), fun i h => (hP p (p1 hp)).2.1 i (blo_104 h),
      Eventually.mono (projection_eq_of_bracket_eq_zero p hp) fun x h symmetric_shear_conjugation k => h symmetric_shear_conjugation fun j a b => k j (mem_sdiff.2 ⟨a, b⟩)⟩
  refine ⟨BinaryPolynomial_1, ⟨a.trans p1, p2.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)⟩, .inl ⟨H, h0, h1.trans lift_residue_coordinates_2, h2⟩⟩
  have decode_assignment : (1 : ℝ) ≤ (E + 1 : ℕ) := by simp
  have shifted_commutator_sandwich_eq_zero : ((E + 1 : ℕ) * T) ^ (8 * (J.card : ℝ) ^ 2 / e) ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 7) S * T ^ (8 * (S : ℝ) ^ 2 / e) := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le decode_assignment hT)
      (by gcongr : _ ≤ 8 * (S : ℝ) ^ 2 / e)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le decode_assignment (z := (8 * S : ℕ)) ?_).trans ?_) (by positivity)
    · rw [div_le_iff₀ e0, sq, ← mul_assoc]; push_cast; gcongr
    · rw [Real.rpow_natCast]; exact_mod_cast (Nat.pow_le_pow_left witt_places _).trans iterate_ack_six_le_ack_eight
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mul_le_mul h_loc_22455 shifted_commutator_sandwich_eq_zero (by positivity) (by positivity))
    (by positivity)).trans ?_) (by positivity)
  rw [← mul_assoc, ← mul_assoc, ← pow_three']
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ mixed_anticommutator_eq_scaled_delta (by norm_num)).trans distinguished_value_2) (by positivity)

end

end AnalyticFieldExtensions_2
