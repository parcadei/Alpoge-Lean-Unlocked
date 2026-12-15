import P.WittCoefficientSubmoduleMembership_M14404

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace witt_coefficient_submodule_membership

theorem sum_coordinate_weights_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : RelationTerm (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prod_pow_mem_indexed_ideal {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have ten_101 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact hmul _ _ _ _ (ten_101 v (b v)) ih

end witt_coefficient_submodule_membership

open witt_coefficient_submodule_membership in
theorem augment_matrix : witt_coefficient_submodule_membership := by
  intro special_linear h_loc_6968 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_loc_6968 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := special_linear p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : RelationTerm (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have exi_115 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [exi_115, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_loc_9509 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, wed_100, hi, hk⟩ := h_loc_9509
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero wed_100 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp wed_100]
    simp [hz]
  push Not at h_loc_9509
  obtain ⟨height_bihomogeneous_le, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have house_zero_2 : ∀ i k, i ∉ A → k ∈ A → exists_ring_maps_with_nilpotent_images p b (i, k) = 0 := by
    intro i k hi hk
    simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_loc_9509 v wed_100 (h ▸ hi))
    · simp
  have h_le_6269 : Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : RelationTerm (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_coordinate_weights_eq_weight, ← sum_coordinate_weights_eq_weight, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_loc_17559 := weight_le_index (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← height_bihomogeneous_le i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => house_zero_2 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have height_bound_prod := prod_pow_mem_indexed_ideal (witt_evaluation_submodule p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ height_bound_prod
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) / p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤ θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight (fun v : RelationTerm (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end w_arith.FixedDegree_1
