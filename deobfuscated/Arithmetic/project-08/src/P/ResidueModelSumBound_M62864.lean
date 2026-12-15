module

public import P.ExistsTensorPowerBoundOfMonotone_M44935
public import P.AffineRelationBifiltrationTransfer_M27731

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteProduct_2
open finite_index_family_2

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev position_index_family (pos : Λ → double_block_equiv) (u : ℕ) :=
  affine_relation_bifiltration_transfer (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def position_transfer_condition (pos : Λ → double_block_equiv) (hm : Moc_101 κ → Λ) (h : ℕ) : Prop :=
  ∀ load : EquivariantResidueModel (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : PairedFrameCondition (κ * h) → Λ,
    ∑ s, ∑ i, load s i * dist (pos (π (marked_residue_condition s (marked_label i false)))) (pos (π (marked_residue_condition s (marked_label i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (measure_condition_of_local_transfer e))) (pos (hm (rescale_ultrascale e))) ≤ 3

theorem equivariant_residue_model_bound [Nontrivial Λ] {pos : Λ → double_block_equiv} (hpos : Function.Injective pos) {hm : Moc_101 κ → Λ}
    (co_mul_vec_eq_map_of_real_mul_vec : position_transfer_condition pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : EquivariantResidueModel (κ * h) → (MarkedLabel → Q) → ℚ) (sz : EquivariantResidueModel (κ * h) → Fin 4 → ℕ) (log_height_le_of_size_bound : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, rational_family_comparison H (R s) (eval_section_eq_edge_sum marked_label fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    rational_family_comparison (H ^ (κ * h) ^ 2) (push (hm ∘ rescale_ultrascale) (exists_biquadratic_expansion R)) (exists_uniform_valuation_bound_of_is_algebraic m (position_index_family pos u)) := by
  obtain ⟨π, combine_arithmetic_bounds, product_index_transfer⟩ := co_mul_vec_eq_map_of_real_mul_vec (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (rational_family_estimate R sz log_height_le_of_size_bound hR π (hm ∘ rescale_ultrascale)).functional_comparison_of_tensor_comparison ?_
  have eva_108 : ∀ w : EquivariantResidueModel (κ * h) × Fin 4 ⊕ Moc_101 (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, log_height_le_of_size_bound _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : EquivariantResidueModel (κ * h) × Fin 4 ⊕ Moc_101 (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (marked_residue_condition w.1 (marked_label w.2 b))) fun e b => cond b ((hm ∘ rescale_ultrascale) e) (π (measure_condition_of_local_transfer e)) with smo_100
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine weighted_edge_length_bound en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [smo_100, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using combine_arithmetic_bounds
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : Moc_101 (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (product_index_transfer e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (Moc_101 (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem residue_model_sum_bound {g J : ℕ} (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → IntegralityAndDegreeGrowthBounds g k} (hτ : τ ∈ local_derivation_defect_le g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : EquivariantResidueModel g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have exists_square_decomposition_of_quartic : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [local_derivation_defect_le, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have exh_100 : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast h_loc_16021) blo_104
  have h_mem_588 : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left exh_100 (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end Ari_102.transcendental_curve_parameter_spec.FiniteProduct_2
