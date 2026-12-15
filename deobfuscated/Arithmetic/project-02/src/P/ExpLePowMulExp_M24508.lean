import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace masked_coefficient_condition

theorem abs_int_le_exp_height {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (lie_hom_of_commutator (c : 𝓞 F)) := by
  unfold lie_hom_of_commutator
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem sea_100 {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.Pol_101) := by
  unfold BlockMatrixModel.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.mon_empty]

end masked_coefficient_condition

theorem core_comparison_for_masked_coefficients : index_block_core_comparison_condition := by
  classical
  intro hne_107 hH A T K a Q' M select_player_value y e hK hQ h_arg_13749 _hι hV
  have hN := hK.num
  have hF := hne_107 A.Pol_101 T.n
  have tan_101 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have exh_100 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_loc_24509 : (0 : ℝ) < (Q' : ℝ) := (hN.prime_pow_pos 13).trans_le hQR
  have h_loc_23628 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.scale_j_pos.le (hN.prime_pow_pos 13) hQR
  have h_le_3640 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.scale_j_pos.le h_loc_24509.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.scaled_div_pow_le hN.scale_j_pos.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.scale_j_pos (hN.prime_pow_pos 13)).le
  have hx0 : 0 ≤ K.x := hN.bounded_complexity_polynomial_locus.2.2.2.2.2
  have hoff : ∀ I, K.exists_common_exceptional_integer I ≤ K.x := fun I => by unfold BlockMatrixModel.exists_common_exceptional_integer; split_ifs <;> linarith
  have h_loc_5236 : K.exists_common_exceptional_integer ∅ = 0 := by simp [BlockMatrixModel.exists_common_exceptional_integer]
  have h_le_641 : ∀ l, 3 * K.x ≤ a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.homogeneous_relation_matrix l).1)
  have h_loc_2028 : ∀ l I, K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I := fun l I => by
    unfold BlockMatrixModel.log_terms_le_fractional_powers; simp only [h_le_641 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.homogeneous_relation_matrix l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.scale_j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.InvolutionPreservingRepresentation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 exh_100
  have h_loc_8379 : ∀ v l, lie_hom_of_commutator (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' h_loc_24509).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, lie_hom_of_commutator (((a.q : ℕ) : A.Pol_101) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) exh_100.le) (by
        rw [Real.exp_nat_mul, Real.exp_log tan_101]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.Pol_101) ^ (a.InvolutionPreservingRepresentation l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l *
        Real.exp (K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : ring_element_condition_1 T.n (((a.q : ℕ) : A.Pol_101) ^ (a.InvolutionPreservingRepresentation l - e v l) * y v l) := by
      have h1 : ring_element_condition_1 T.n (((((a.q : ℕ) : ℤ) ^ (a.InvolutionPreservingRepresentation l - e v l) : ℤ) : A.Pol_101)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : lie_hom_of_commutator (((a.q : ℕ) : A.Pol_101) ^ (a.InvolutionPreservingRepresentation l - e v l) * y v l) ≤
        a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.Pol_101) ^ (a.InvolutionPreservingRepresentation l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.InvolutionPreservingRepresentation l - e v l)
      have h3 := h_loc_8379 v l
      have h4 : ((a.InvolutionPreservingRepresentation l - e v l : ℕ) : ℝ) = a.InvolutionPreservingRepresentation l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.InvolutionPreservingRepresentation l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.finite_exponent_condition_1 _ _ hfl hz (by linarith [h_le_641 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [h_loc_2028 l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log tan_101]
  choose block_matrix_complexity_bound h_loc_15537 using hw
  choose c0 hc0 using hV.flat.2.2.2
  have h_loc_2021 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := masked_coefficient_condition.abs_int_le_exp_height (F := A.F) (c0 v h l)
    have h2 := h_loc_8379 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (h_loc_23628.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.InvolutionPreservingRepresentation l else 0
    else block_matrix_complexity_bound v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v wed_100 => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.scale_j_pos.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases wed_100 : v ∈ T.small
    · simp only [c, wed_100, ↓reduceDIte]
      rw [h_loc_2028 l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg tan_101.le _), mul_comm, h_loc_5236, sub_zero]
        exact mul_le_mul_of_nonneg_left (h_loc_2021 v wed_100 l) (pow_nonneg tan_101.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, wed_100, ↓reduceDIte]
      exact (h_loc_15537 v l).2.2 I
  ·
    by_cases wed_100 : v ∈ T.small
    · have h0 : c0 v wed_100 l = 0 := by
        have h := hc0 v wed_100 l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, wed_100, h0]
    · simp only [c, wed_100, ↓reduceDIte]
      exact (h_loc_15537 v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v wed_100 l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [h_loc_2028 l ∅, h_loc_5236, sub_zero]
      split_ifs with hI
      · exact h_loc_2021 v wed_100 l
      · simp
    · funext l I
      simp only [c, wed_100, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases wed_100 : v ∈ T.small
    · simp only [c, wed_100, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v wed_100]
      rw [masked_coefficient_condition.sea_100, hc0 v wed_100 l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, wed_100, ↓reduceDIte]
      exact (h_loc_15537 v l).1

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
