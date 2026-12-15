import P.IntegerInvariantNonneg_M28699

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open compatible_extension_domain_condition in
theorem dedekind_domain_criterion : compatible_extension_domain_condition := by
  intro _ h_loc_5159 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 norm_inv_two_mul_i_le_one mul_vec_mem_kernel
  classical
  set L : ℝ := Real.log q with h_loc_21268
  have tangent_size_one_of_height_axioms : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) tangent_size_one_of_height_axioms
  have h_loc_5194 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h_le_2791 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast mul_vec_mem_kernel
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have h_loc_23611 : L ≤ i * L := by nlinarith
  have h_loc_6551 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨h_le_6942, -, hM, hU, -⟩ := H.small
  obtain ⟨h_ne_zero_1092, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have h_loc_10578 : H.U ≠ 0 := H.ne.2.1
  have homogeneous_pred : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_le_7678 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have h_le_7185 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_1938 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := homogeneous_pred f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h_loc_3717 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have h_loc_9578 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_loc_1336 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have polynomial_extension : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_loc_22873 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_loc_23715 : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have h_loc_5097 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast homogeneous_pred f
  have h_loc_22864 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set log_104 : ℕ := ⌈lie_hom_of_commutator H.U / L⌉₊ with h_arg_1244
  have h_le_3272 : lie_hom_of_commutator H.U ≤ log_104 * L := by
    have := Nat.le_ceil (lie_hom_of_commutator H.U / L)
    rwa [div_le_iff₀ hL] at this
  have h_loc_13391 : (log_104 : ℝ) * L ≤ lie_hom_of_commutator H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (compatible_extension_domain_condition.integer_invariant_nonneg H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with h_arg_13644
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [h_arg_13644]; push_cast; ring
  have h_ne_zero_1249 : (0 : ℝ) ≤ c.θ := by linarith
  have dimension_eq : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left h_loc_6551 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have dimension_eq_1 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_loc_9578 h_ne_zero_1249; linarith
  have polynomial_data_16 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_loc_3717 h_ne_zero_1249; linarith
  have submodule_norm_bounds : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right polynomial_extension h_ne_zero_1249; linarith
  obtain ⟨m', h_le_1699, h_loc_2926⟩ := h_loc_5159 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 h_loc_10578) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with h_arg_7427
  have hS : lie_hom_of_commutator (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * degree_exponential_bound F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := compatible_extension_domain_condition.modular_size_mul_le H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right h_loc_22864 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have h_loc_16074 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have h_le_3541 : ∀ f, lie_hom_of_commutator (β * H.y f) ≤ e0 * L := fun f => by have := h_loc_2926 f; linarith
  have h_le_8144 : log_104 ≤ e0 := by
    have h : (log_104 : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨exists_preimage_of_mem_degree_zero, B, h_loc_10605, h_ne_zero_861, hB⟩ := H.solve β
  have height_ratio_le : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using height_ratio_le
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with h_arg_14537
  have h_le_768 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (h_loc_1938 f)]; push_cast; ring
  have h_loc_6344 : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [h_arg_14537]; push_cast [Nat.cast_sub h_le_768]; ring
  have h_le_3911 : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_loc_1938 f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have h_le_53 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_loc_1938 f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 log_104 L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, exists_preimage_of_mem_degree_zero]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![log_104, i, e0 - log_104, eT - log_104]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - log_104
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have mem_zero_locus_iff : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have successor_relation_term : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have h_loc_22997 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have homogeneous_eval_ne_zero_and_place : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have h_loc_3869 : Y (.inr (.inl 3)) = exists_preimage_of_mem_degree_zero := by rw [hY]; rfl
  have valuation_bound_of_total_degree : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have quadratic_residual_le_two : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have relation_term_of_sum_index : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have specialize_integer_variables : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have h_loc_3652 : e (.inr (.inl 0)) = log_104 := by rw [he]; rfl
  have leibniz_defect_le_1 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - log_104 := by rw [he]; rfl
  have h_loc_9868 : e (.inr (.inl 3)) = eT - log_104 := by rw [he]; rfl
  have specialize_coefficients : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have split_variable_equiv : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - log_104 := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨mem_zero_locus_iff l, specialize_integer_variables l⟩, successor_relation_term, h_loc_22997, leibniz_defect_le_1, fun f ψ => ⟨split_variable_equiv f ψ, fun h => by rw [relation_term_of_sum_index, if_pos h]⟩, ?_, ?_⟩
  ·
    have h_mem_679 : c.θ ≤ i * L + L := by linarith only [norm_inv_two_mul_i_le_one]
    have h_le_3617 : log_104 ≤ eT := by rw [h_arg_14537]; exact h_le_8144.trans (Nat.le_add_right _ _)
    have coefficient_norm_4 : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, h_loc_5194]
    have h_le_5267 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right h_loc_1336 hL.le
    have h_loc_424 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right h_loc_3717 hL.le; linarith
    have h_loc_716 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left coefficient_norm_4 (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h_le_2469 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_le_748 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_loc_21896 : (0 : ℝ) ≤ log_104 * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_le_4484 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_le_656 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_le_469 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_loc_1131 : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by unfold lie_hom_of_commutator; simp [house]
    have h_loc_9555 : ring_element_condition_1 n (0 : 𝓞 F) := by simpa using h_ne_zero_1092 0
    have h_le_7292 : lie_hom_of_commutator H.U ≤ e0 * L := by linarith only [hU, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249, h_loc_16074]
    have h_le_1331 : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) h_ne_zero_1249
    have h_loc_9387 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) h_le_2469
      rw [h_loc_6344, he0]; linarith only [h1, h_le_4484, h_le_656, hi1, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [mem_zero_locus_iff, specialize_integer_variables]
      obtain ⟨-, hwk, hzf, h_le_1280⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 h_le_2469 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right h_loc_22873 h_ne_zero_1249
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_679 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, submodule_norm_bounds, h_ne_zero_1249]
      · linarith only [h_le_1280, h3, h4, h_loc_716, h_loc_424, h_le_5267, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [successor_relation_term, h_loc_3652]
        refine ⟨by rw [hU']; exact h_ne_zero_1092 U', by linarith only [h_loc_13391, hU, h_loc_23611, hi1, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249],
          by linarith only [h_le_3272, h_le_5267, hL]⟩
      · rw [h_loc_22997, leibniz_defect_le_1]
        refine ⟨by rw [hM']; exact h_ne_zero_1092 M', by linarith only [hi1, submodule_norm_bounds, h_ne_zero_1249], by linarith only [hM, h_mem_679, h_le_5267, hL]⟩
      · rw [homogeneous_eval_ne_zero_and_place, em]
        have hN : lie_hom_of_commutator ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := log_height_le_of_house_le h2 h1
          rw [Real.log_pow, ← h_loc_21268] at this
          exact this
        have h_le_2881 : lie_hom_of_commutator β ≤ e0 * L := by linarith
        have h_le_297 : lie_hom_of_commutator (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [h_arg_7427]; ring
          rw [this]
          exact log_height_sub_mul_log_le h_le_748 h_le_2881 hN
        have hm := log_height_le_add_log_three (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - lie_hom_of_commutator H.U) H.place.1 h_loc_10578 (by linarith only [h_le_7292, h_loc_5194]) (by rw [sub_add_cancel]; exact h_le_297)
        have commute_adjoin_of_commute_pow : ((e0 - log_104 : ℕ) : ℝ) = e0 - log_104 := Nat.cast_sub h_le_8144
        refine ⟨by rw [mul_comm]; exact h_ne_zero_1092 m', ?_, ?_⟩ <;> rw [commute_adjoin_of_commute_pow]
        · linarith only [he0, h_le_4484, h_loc_21896, submodule_norm_bounds, h_ne_zero_1249]
        · linarith only [hm, h_loc_13391, h_le_2791, hL2, h_le_5267, hL]
      · rw [h_loc_3869, h_loc_9868]
        obtain ⟨h_arg_10650, h_loc_19417⟩ := h_ne_zero_861
        have hsum : exists_preimage_of_mem_degree_zero * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, h_loc_10605]; ring
        have analytic_polynomial_condition_of_special_linear : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg h_le_748 (mul_nonneg (by positivity) h_ne_zero_1249)
        have h_loc_5629 : ∀ f ∈ (Finset.univ : Finset Φ),
            lie_hom_of_commutator (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (h_loc_5097 f) h_ne_zero_1249
          refine log_height_sub_mul_log_le analytic_polynomial_condition_of_special_linear ?_ ?_
          · have t1 := compatible_extension_domain_condition.modular_size_mul_le H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := compatible_extension_domain_condition.modular_size_mul_le (β * H.y f) (aeval c.z (c.Λ f))
            have matrix_submodule_bound_combined := h_le_3541 f
            linarith only [t1, t2, matrix_submodule_bound_combined, hl, hlt, hM]
          · have t1 := compatible_extension_domain_condition.modular_size_mul_le (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, h_le_7292]
        have h_loc_15672 := height_sum_le_add_card Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) analytic_polynomial_condition_of_special_linear) h_loc_5629
        rw [← hsum, Finset.card_univ] at h_loc_15672
        have h_loc_21374 : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, h_loc_22864]
        have h_le_8756 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := log_height_le_add_log_three (x := exists_preimage_of_mem_degree_zero) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - lie_hom_of_commutator H.U)
          H.place.1 h_loc_10578 (by linarith only [h_le_8756, h_loc_5194, h_le_7292, h_le_1331]) (by linarith only [h_loc_15672])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_679 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) h_le_2469
        have h_loc_6340 : ((eT - log_104 : ℕ) : ℝ) = eT - log_104 := Nat.cast_sub h_le_3617
        refine ⟨by rw [h_loc_19417]; exact h_ne_zero_1092 _, ?_, ?_⟩ <;> rw [h_loc_6340]
        · linarith only [h_loc_9387, h_loc_21896, submodule_norm_bounds, h_ne_zero_1249]
        · linarith only [hA, h_loc_6344, h_loc_13391, hP1, hP2, h_loc_21374, hKL, h_le_2791, hL2, h_loc_716, h_loc_424, h_le_5267, hL, h_loc_5194]
    ·
      rw [valuation_bound_of_total_degree, specialize_coefficients]
      obtain ⟨y'', h_loc_10606⟩ := hy' f
      have hGf := hG f
      have h_ne_zero_631 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_2469
      have h_loc_17460 : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have h_loc_24041 : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_2469
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_2469
        rw [hGf]; linarith only [h_le_656, h_loc_24041, hli]
      refine ⟨by rw [h_loc_10606, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_ne_zero_1092 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_loc_17460, h_le_4484, he0, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249]
      · have h_loc_10407 := h_le_3541 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_loc_10407, h_ne_zero_631, h_le_5267, hL]
    ·
      rw [quadratic_residual_le_two, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have h_loc_5694 := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_le_53 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have abv_100 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact h_ne_zero_1092 _, ?_, ?_⟩
      · linarith only [h5, h_loc_9387, submodule_norm_bounds, h_ne_zero_1249]
      · linarith only [h_loc_5694, abv_100, hU, h_loc_16074, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249, h_le_5267, hL]
    ·
      rw [relation_term_of_sum_index, split_variable_equiv]
      have stable_subspace_of_commuting_span : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (h_loc_1938 f), Nat.sub_sub]; ring
      have analytic_geometry : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := h_loc_5097 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, h_loc_23715, hK2, h_loc_3717]
      have integral_finset : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at stable_subspace_of_commuting_span ⊢; linarith only [t1, t2, stable_subspace_of_commuting_span]
      have height_linear_forms_le : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul integral_finset hi1 h_le_2469 (by positivity)
      have h_loc_3576 := mul_nonneg analytic_geometry h_le_2469
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_loc_24055 : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have h_loc_5629 := H.term f ψ h
        obtain ⟨y'', h_loc_10606⟩ := hy' f
        have h_loc_11663 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left h_loc_24055]
        rw [h_loc_11663] at hcast analytic_geometry integral_finset height_linear_forms_le h_loc_3576
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left h_mem_679 analytic_geometry
          have t2 := mul_le_mul_of_nonneg_right integral_finset hL.le
          linarith only [t1, t2]
        refine ⟨by rw [h_loc_10606, mul_assoc]; exact h_ne_zero_1092 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [height_linear_forms_le, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_ne_zero_1249]
        · linarith only [h_loc_5629, hP, h_loc_424, h_le_5267, hL]
      · refine ⟨h_loc_9555, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [height_linear_forms_le, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_ne_zero_1249]
        · rw [h_loc_1131]; linarith only [h_loc_3576, h_le_5267, hL]
    ·
      rw [vA, eA]
      have stable_subspace_of_commuting_span : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : log_104 ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (h_le_8144.trans (h_le_53 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - log_104 : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - log_104 * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_le_53 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at stable_subspace_of_commuting_span ⊢; exact mul_le_mul stable_subspace_of_commuting_span hi1 h_le_2469 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_2469
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have abv_100 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_loc_24055 : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have h_loc_13275 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : lie_hom_of_commutator (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + lie_hom_of_commutator H.U := by
          rw [h_loc_13275]
          have t1 := compatible_extension_domain_condition.modular_size_mul_le (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have matrix_submodule_bound_combined := hμ.2
          linarith only [t1, t2, matrix_submodule_bound_combined]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right h_loc_24055 h_ne_zero_1249
        have hA := log_height_le_add_log_three H.place.1 h_loc_10578 (add_nonneg h_ne_zero_1249 (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_1249)) hl
        refine ⟨h_ne_zero_1092 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_loc_21896, h_loc_9387, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_ne_zero_1249]
        · linarith only [hA, abv_100, h4, h_loc_13391, hU, h_loc_16074, hmt, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_ne_zero_1249, h_le_2791, hL2, h_le_5267, hL]
      · refine ⟨h_loc_9555, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_loc_21896, h_loc_9387, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_ne_zero_1249]
        · rw [h_loc_1131]; linarith only [abv_100, h4, h_loc_13391, hU, h_loc_16074, dimension_eq_1, submodule_norm_bounds, h_ne_zero_1249, h_le_5267, hL]
  ·
    have tan_101 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have dependent_pair_germ_bound : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, mem_zero_locus_iff, specialize_integer_variables]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => normalized_aeval_mem_chart _ _ _ _ _ (c.lead f).1.2.2.1
    have h_le_3617 : log_104 ≤ eT := by rw [h_arg_14537]; exact h_le_8144.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [extended_equations]
      rw [aeval_rename, dependent_pair_germ_bound, normalized_aeval_mem_chart c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [extended_equations, map_sub, map_mul, map_sum, aeval_X, aeval_rename, dependent_pair_germ_bound, hΛ]
      simp only [h_loc_22997, leibniz_defect_le_1, valuation_bound_of_total_degree, specialize_coefficients, h_loc_3869, h_loc_9868, successor_relation_term, h_loc_3652, quadratic_residual_le_two, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := h_loc_1938 f; omega
        rw [h_arg_14537, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel (h_le_3911 f))]; push_cast; ring
      have matrix_submodule_bound_combined : (exists_preimage_of_mem_degree_zero : F) / (q : F) ^ (eT - log_104) * ((H.U : F) / (q : F) ^ log_104) = ((exists_preimage_of_mem_degree_zero * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel h_le_3617)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, matrix_submodule_bound_combined]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - exists_preimage_of_mem_degree_zero * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, h_loc_10605]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [extended_equations, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_loc_24055 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, dependent_pair_germ_bound,
          normalized_aeval_mem_chart c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [homogeneous_eval_ne_zero_and_place, em, successor_relation_term, h_loc_3652, relation_term_of_sum_index, split_variable_equiv, valuation_bound_of_total_degree, specialize_coefficients, if_pos h, min_eq_left h_loc_24055]
        have h_loc_7960 : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel h_le_8144), div_pow_mul_div_pow _ _ h_loc_7960, pow_add]
        rw [h_arg_7427]
        field_simp
        push_cast
        ring
      · simp only [extended_equations, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [extended_equations, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_loc_24055 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, dependent_pair_germ_bound, normalized_aeval_mem_chart c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [quadratic_residual_le_two, eB, vA, eA, if_pos h, successor_relation_term, h_loc_3652, min_eq_left h_loc_24055]
        have hle : log_104 ≤ eT - c.lam f * i + c.mu f ψ * i := (h_le_8144.trans (h_le_53 f)).trans (Nat.le_add_right _ _)
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [extended_equations, if_neg h, map_zero]

end w_arith.Flat
