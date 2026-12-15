module
public import P.IntermediateNumberFieldCondition_M46962

@[expose] public section

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

open NumberField Module
open scoped nonZeroDivisors

theorem InfinitePlaceSeminorms.nonneg_of_invariant_approximation {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem one_le_abs_discr (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem extension_bound_of_finset_estimate (hP : number_field_subextension_condition_2) (hR : number_field_extension_property_26)
    (hW : number_field_generation_condition_3) (hA : intermediate_extension_condition_1)
    (hS : number_field_extension_hypothesis_5) (hC : coordinate_adjoin_hypothesis) : number_field_integrality_condition_7 := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem submodule_bound_of_intermediate_field (h_loc_23653 : number_field_integrality_condition) (h_loc_13445 : number_field_integrality_condition_7) (hCD : number_field_extension_condition_1)
    (h_mem_2400 : number_field_independence_condition_3) (h_loc_18809 : fractional_ideal_integral_scaling) (h_le_6571 : discriminant_bounds_for_index_and_norms) (h_loc_7919 : subfield_generation_condition_1)
    (h_loc_23428 : exists_place_with_large_norm_of_sub_smul) (h_loc_12512 : intermediate_number_field_condition_4) (h_loc_16078 : subfield_embedding_condition) (h_le_3634 : subfield_extension_condition)
    (hCS : subfield_comparison_condition_1) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : InfinitePlaceSeminorms K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        WeightedLatticeBasis N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨h_loc_9676, h_mem_738⟩ := h_loc_13445
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := one_le_abs_discr K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (h_loc_9676 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG hlo_136 => ?_⟩
    have hD := one_le_abs_discr K
    set D : ℝ := ((discr K).natAbs : ℝ) with h_arg_1973
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, eq_zero_of_rat_mul_integral, lam, homogeneous_pred, h_le_7658, stable_subspace_of_commuting_span⟩ := h_mem_2400 hCD K E N M hFG hlo_136 hnt
    obtain ⟨I, I₁, h_arg_3391, hI₁, hnorm, hint⟩ := h_loc_18809 hCD K E M f hFG hfM eq_zero_of_rat_mul_integral
    obtain ⟨h_arg_3605, h_loc_19390⟩ := h_le_6571 h_loc_23653 K E N M f lam I I₁ eq_zero_of_rat_mul_integral homogeneous_pred h_arg_3391 hnorm h_le_7658 stable_subspace_of_commuting_span
    obtain ⟨N', tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := h_loc_7919 K E N f
    have hle_121 : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton eq_zero_of_rat_mul_integral, hE] at h1
      omega
    have h_loc_6560 : (quotient_lattice M f).FG := hFG.map _
    have h_loc_12334 :
        Submodule.span K (quotient_lattice M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (quotient_lattice M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [quotient_lattice]
      rw [hcoe, Submodule.span_image, hlo_136, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', h_loc_24045, I', C', h_loc_13533, h_le_2822, h_le_162, h_arg_5333⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) hle_121 N' (quotient_lattice M f) h_loc_6560 h_loc_12334
    obtain ⟨h_arg_6222, h_lt_96, h_arg_5119, hint', h_arg_5817, h_arg_180⟩ := h_loc_13533
    obtain ⟨κ, h_le_1469, h_le_1871, h_loc_13004, h_le_4083, -⟩ := h_mem_738 K
    rw [hd] at h_le_1871 h_le_4083
    have hcard : Fintype.card ι = m := by
      rw [← hle_121, Module.finrank_eq_card_basis b']
    obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_arg_12045, h_le_6898, h_loc_23888⟩ := h_loc_12512 K E N M f κ N' b' h_loc_13004 hfM eq_zero_of_rat_mul_integral rat_norm_inv_two_le_one h_arg_6222
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have hei_109 : ∀ a, lam ≤ 8 * Q * C' * h_loc_24045 a := by
      intro a
      have h_mem_1607 : b (some a) ∈ M := h_le_6898 _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [h_arg_12045 a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => rat_norm_inv_two_le_one w (b (some a))
      obtain ⟨w, hw⟩ := h_loc_23428 K E N M Q f lam h_le_4083 hfM h_le_7658 stable_subspace_of_commuting_span (b (some a)) h_mem_1607 hsn t
      have ht := ht w
      rw [h_arg_12045 a] at ht
      have height_linear_forms_le := (h_arg_5817 a w).2
      have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have h_loc_24617 : (0 : ℝ) ≤ C' := by linarith
    have h_loc_8506 : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have h_le_1023 : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_loc_24045 a := by
      intro a w
      have h1 := h_loc_23888 a w
      have h2 := (h_arg_5817 a w).2
      have h3 := h_le_7658 w
      have h4 := hei_109 a
      have hla := h_lt_96 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * h_loc_24045 a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * h_loc_24045 a) + κ * (8 * Q * C' * h_loc_24045 a) := by gcongr
        _ = C'' * h_loc_24045 a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at h_arg_3605 h_loc_19390
    subst analytic_polynomial_condition_of_special_linear
    have h_loc_16134 := h_loc_16078 K E N b N' b' h_loc_24045 lam δ C' C'' tangent_size_one_of_height_axioms h_arg_12045 h_lt_96 homogeneous_pred h_loc_24617 (by linarith)
      h_arg_180 h_loc_19390 hlift
    have h_loc_398 := h_le_3634 K E M b b' I₁ I' h_le_6898 h_arg_12045 (fun a ha => hint a ((h_arg_3391 a).2 ha)) hint'
    rw [hcard] at h_loc_16134
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_loc_13171
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h_le_5729 : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have integral_finset : 1 ≤ C := le_trans hδ1 h_le_5729
    have h_loc_10275 : ∀ a : ι, C' * C'' ≤ C := by
      intro a
      have hm1 : (1 : ℝ) ≤ m := by
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hcard] at this
        exact_mod_cast this
      have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
        have : 0 ≤ C' * C'' := by positivity
        nlinarith
      have h2 : (m : ℝ) * C' * C'' ≤ C := by
        have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
        nlinarith
      linarith
    have h_loc_15639 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_loc_10275 a]
    have h_loc_23263 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_loc_10275 a]
    have hN := N.nonneg_of_invariant_approximation
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_loc_24045, I₁ * I', C,
      ⟨h_le_6898, ?_, ?_, ?_, ?_, ?_⟩, integral_finset, ?_, ?_⟩
    · rintro (_ | a)
      · exact homogeneous_pred
      · exact h_lt_96 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact h_loc_398
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := h_loc_19390 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right h_le_5729 (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := h_le_7658 w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left homogeneous_pred.le integral_finset
          linarith
      · refine ⟨?_, ?_⟩
        · change h_loc_24045 a / C ≤ N.toFun w (b (some a))
          have h1 := (h_arg_5817 a w).1
          have h2 := tangent_size_one_of_height_axioms w (b (some a))
          rw [h_arg_12045 a] at h2
          have h3 : h_loc_24045 a / C ≤ h_loc_24045 a / C' :=
            div_le_div_of_nonneg_left (h_lt_96 a).le (by linarith) (h_loc_15639 a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * h_loc_24045 a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_loc_23263 a) (h_lt_96 a).le)
    · rintro (_ | a) w s
      · exact (h_loc_16134 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_loc_24045 a
        have h1 := (h_loc_16134 w s).2 a
        have h2 : C' * N.toFun w s / h_loc_24045 a ≤ C * N.toFun w s / h_loc_24045 a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_loc_15639 a) (hN w s)) (h_lt_96 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_le_1469 h_le_1871 h_le_2822
        h_arg_5333).2
      have h_loc_16157 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have h_loc_1277 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul h_arg_3605 h_le_162 h_loc_1277 (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_le_1469 h_le_1871 h_le_2822
        h_arg_5333).1
      exact h

theorem number_field_submodule_reduction (h_loc_23653 : number_field_integrality_condition) (h_loc_13445 : number_field_integrality_condition_7) (hCD : number_field_extension_condition_1)
    (h_mem_2400 : number_field_independence_condition_3) (h_loc_18809 : fractional_ideal_integral_scaling) (h_le_6571 : discriminant_bounds_for_index_and_norms) (h_loc_7919 : subfield_generation_condition_1)
    (h_loc_23428 : exists_place_with_large_norm_of_sub_smul) (h_loc_12512 : intermediate_number_field_condition_4) (h_loc_16078 : subfield_embedding_condition) (h_le_3634 : subfield_extension_condition)
    (hCS : subfield_comparison_condition_1) : integral_local_model_condition := by
  have nonvanishing_on_closed_ball_of_frequently := submodule_bound_of_intermediate_field h_loc_23653 h_loc_13445 hCD h_mem_2400 h_loc_18809 h_le_6571 h_loc_7919 h_loc_23428 h_loc_12512 h_loc_16078 h_le_3634 hCS
  choose c hc using nonvanishing_on_closed_ball_of_frequently
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG hlo_136 => ?_⟩
  have hD := one_le_abs_discr K
  obtain ⟨ι, hι, b, lam, N₀, C, h_loc_10644, integral_finset, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG hlo_136
  obtain ⟨h_le_6898, homogeneous_pred, h_le_7843, hint, noe_100, h_loc_16134⟩ := h_loc_10644
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have h_loc_15676 : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ h_loc_15676, ?_⟩
  · rw [Basis.reindex_apply]; exact h_le_6898 _
  · exact mul_pos (by linarith) (homogeneous_pred _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (noe_100 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_loc_16134 (e.symm a) w s
    have hl := homogeneous_pred (e.symm a)
    rw [le_div_iff₀ hl] at h
    have analytic_geometry : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h analytic_geometry
      _ = C ^ 2 * N.toFun w s := by ring
  · have analytic_geometry : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ analytic_geometry hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
