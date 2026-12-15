module

public import P.FiltrationBreakpoints_M93599

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset indexed_three_by_three_matrix} {j : ℕ} {L : ℝ}

def pair_sum_setoid (x : κ → configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) : indexed_event_family κ E (CMFieldProperties_1 I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties_1.scaled_pair_sum (x q.1 q.2))

def indexed_matrix_event_family (R : indexed_event_family κ E Ω) (x' : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    indexed_event_family κ E (Ω × CMFieldProperties_1 I j) := fun q =>
  (R q).prod (pair_sum_setoid (fun _ => x') I E j q)

theorem coeff_sq_le_log_card (hj : #I ≤ j) :
    CompatibleLieEmbedding I j * det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  have hc : Fintype.card (CMFieldProperties_1 I j) ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties_1 I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : CompatibleLieEmbedding I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
    rw [CompatibleLieEmbedding, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [det_scaled_evaluations_eq_smul, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc CompatibleLieEmbedding I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : configuration_space indexed_three_by_three_matrix}

theorem constant_family_condition_iff (he : FiltrationBreakpoints E n e) (hx : x'.ProjectiveKobayashiChain) (hE : configuration_level_condition x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties_1 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', pair_sum_setoid (fun _ => x') I E j q ω ω' ↔
        ∀ k, optional_matrix_index q ∈ sharp_mordell_with_iff E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * det_scaled_evaluations_eq_smul j / 2 * Real.log (N k) = configuration_statistic x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → RelationTerm indexed_three_by_three_matrix := Fin.snoc (fun k => x' (e k)) ⊤
  have h_le_4947 : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := linear_independent_of_local_matrix hj Y h_le_4947
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (CMFieldProperties_1 I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [optional_matrix_index, left_flag_mem]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change CMFieldProperties_1.scaled_pair_sum (x' a) ω = CMFieldProperties_1.scaled_pair_sum (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [optional_matrix_index, inr_mem_cutoff_iff, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => relation_term_bound (Y m) I j) (by simp [Y, relation_bound_top])
    rw [configuration_statistic_eq_half ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem BlockMatrixModel.exists_uniform_block_bound (C : BlockMatrixModel ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : indexed_event_family κ E Ω) (hC : tensor_moment_formula C.φ j L) (he : FiltrationBreakpoints E n e) (hL : 0 < L) (hx : x'.ProjectiveKobayashiChain)
    (hE : configuration_level_condition x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.relation_witness_row (indexed_matrix_event_family R x' I j) β = C.relation_witness_row R fun i => β i + γ) ∧
      L * CompatibleLieEmbedding I j + configuration_statistic x' I j ≤ γ ∧
      γ ≤ L * CompatibleLieEmbedding I j + configuration_statistic x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := constant_family_condition_iff (κ := κ) he hx hE hj
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have exh_100 (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have h_loc_1100 : CompatibleLieEmbedding I j = ∑ k, Real.log (N k) := by
    rw [CompatibleLieEmbedding, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (sharp_mordell_with_iff E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.relation_row_invariant_under_equivalence ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (indexed_matrix_event_family R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.event_family_product_extension R N hN _ (fun _ => left_flag_mem _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ pair_sum_setoid (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [h_loc_1100, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.linear_coefficient_quadratic_bound he hL k).1 (exh_100 k); linarith
  · have h1 : ∑ k, C.φ.g (sharp_mordell_with_iff E (e k)) * Real.log (N k) ≤
        L * CompatibleLieEmbedding I j + configuration_statistic x' I j + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) * CompatibleLieEmbedding I j := by
      rw [h_loc_1100, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.linear_coefficient_quadratic_bound he hL k).2 (exh_100 k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (coeff_sq_le_log_card hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (HomogeneousAdditionLaw I)))]

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
