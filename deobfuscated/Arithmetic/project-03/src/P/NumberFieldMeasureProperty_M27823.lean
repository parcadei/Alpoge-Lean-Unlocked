module
public import P.UniformModelCondition_M38986

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem evaluation_field_mem_base_range {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F)
    (k : evaluation_field hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : evaluation_field hM ρ ≤ ⊥ := by
    unfold evaluation_field
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem evaluation_field_genus_zero_algebraic {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F)
    (k : evaluation_field hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := evaluation_field_mem_base_range hM ρ k
  have hk : k = algebraMap L (evaluation_field hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem zero_dimensional_evaluation_relation {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : Der_100 0 M ≃ Der_100 0 M)
    (ε : Der_100 0 M → ℂ) (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (P : MvPolynomial (Der_100 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    twisted_theta_evaluation s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, exists_det_difference_representation, twisted_theta_relation_ideal, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem genus_zero_coordinate_condition {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : Der_100 0 M ≃ Der_100 0 M)
    (ε : Der_100 0 M → ℂ) (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (k : evaluation_field hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    twisted_period_evaluation s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := evaluation_field_mem_base_range hM ρ k
  have hex : ∃ PQ : MvPolynomial (Der_100 0 M) L × MvPolynomial (Der_100 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [twisted_period_evaluation, hex, ↓reduceDIte]
  obtain ⟨hQ, h_arg_2084⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at h_arg_2084
    exact hk (Subtype.ext h_arg_2084)
  exact div_ne_zero (zero_dimensional_evaluation_relation ρ s τ σ ε exists_det_difference_representation _ hP z)
    (zero_dimensional_evaluation_relation ρ s τ σ ε exists_det_difference_representation _ hQ z)

public theorem number_field_measure_property_1 : finite_rank_measure_genus_zero := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ exists_det_difference_representation n r c hc hae
  refine (?_ : ∃ e : Fin n → evaluation_field hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => evaluation_field_genus_zero_algebraic hM ρ (e j), he⟩
  by_cases house_zero_2 : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := house_zero_2
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : evaluation_field hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at house_zero_2
  match n, r, c, hc, hae, house_zero_2 with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, house_zero_2 =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (genus_zero_coordinate_condition hM ρ s τ' σ ε exists_det_difference_representation (r 0) (house_zero_2 0) z) hz
  | m + 2, r, _, _, _, house_zero_2 =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => house_zero_2 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end w_arith.AbelianHeights_1
