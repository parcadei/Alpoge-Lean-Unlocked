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

def indexed_matrix_event_family (R : indexed_event_family κ E Ω) (x' : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : indexed_event_family κ E (Ω × CMFieldProperties_1 I j) := fun q =>
  (R q).prod (pair_sum_setoid (fun _ => x') I E j q)

theorem product_relation_iff {R : indexed_event_family κ E Ω} {x' : configuration_space indexed_three_by_three_matrix} {q} {a b : Ω × CMFieldProperties_1 I j} :
    indexed_matrix_event_family R x' I j q a b ↔ R q a.1 b.1 ∧ pair_sum_setoid (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem coeff_sq_le_log_card (hj : #I ≤ j) : CompatibleLieEmbedding I j * det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  have h1 : Fintype.card (CMFieldProperties_1 I j) ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties_1 I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : CompatibleLieEmbedding I j ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [det_scaled_evaluations_eq_smul, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : configuration_space indexed_three_by_three_matrix}

theorem constant_family_condition_iff (he : FiltrationBreakpoints E n e) (hx : x'.ProjectiveKobayashiChain) (hE : configuration_level_condition x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties_1 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', pair_sum_setoid (fun _ => x') I E j q ω ω' ↔
        ∀ k, optional_matrix_index q ∈ sharp_mordell_with_iff E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * det_scaled_evaluations_eq_smul j / 2 * Real.log (N k) = configuration_statistic x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → RelationTerm indexed_three_by_three_matrix := Fin.snoc (α := fun _ => RelationTerm indexed_three_by_three_matrix) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have h_mono_11 : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ exists_integral_tuple_of_valuation_bound I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := linear_independent_of_local_matrix hj Y h_mono_11 h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (left_flag_mem _))⟩
    · obtain ⟨α, rfl⟩ := he.exists_coordinate_representative ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_mem_cutoff_iff (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => relation_term_bound (Y m) I j) (by rw [hl, relation_bound_top])
    rw [configuration_statistic_eq_half hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem BlockMatrixModel.exists_uniform_block_bound (C : BlockMatrixModel ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : indexed_event_family κ E Ω)
    (hC : tensor_moment_formula C.φ j L) (he : FiltrationBreakpoints E n e) (hL : 0 < L) (hx : x'.ProjectiveKobayashiChain) (hE : configuration_level_condition x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.relation_witness_row (indexed_matrix_event_family R x' I j) β = C.relation_witness_row R fun i => β i + γ) ∧ L * CompatibleLieEmbedding I j + configuration_statistic x' I j ≤ γ ∧
      γ ≤ L * CompatibleLieEmbedding I j + configuration_statistic x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / L := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  obtain ⟨N, fr, hfr, hA⟩ := constant_family_condition_iff (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have exh_100 (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : CompatibleLieEmbedding I j = ∑ k, Real.log (N k) := by
    rw [CompatibleLieEmbedding, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (sharp_mordell_with_iff E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.relation_row_invariant_under_equivalence (R' := fun q => (indexed_matrix_event_family R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.event_family_product_extension R N hN _ (fun _ => left_flag_mem _) (fun q a b => product_relation_iff.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.linear_coefficient_quadratic_bound he hL k).1 (exh_100 k)]
  · have h1 : ∑ k, C.φ.g (sharp_mordell_with_iff E (e k)) * Real.log (N k) ≤
        L * CompatibleLieEmbedding I j + configuration_statistic x' I j + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) * CompatibleLieEmbedding I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.linear_coefficient_quadratic_bound he hL k).2 (exh_100 k)]
    have h2 := mul_le_mul_of_nonneg_left (coeff_sq_le_log_card hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (HomogeneousAdditionLaw I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) * CompatibleLieEmbedding I j =
        e (Fin.last n) ^ 2 / (4 * L) * (CompatibleLieEmbedding I j * det_scaled_evaluations_eq_smul j ^ 2) := by ring
    linarith

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
