import P.LocalCoordinateHeight_M15213
import P.ExistsBoundedHeightPolynomialData_M67213
import P.AbsoluteValueExtensionEstimate_M63233

noncomputable section

namespace w_arith.ExtensionMatrices

open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound.Moc_101 NumberField Height Module AbcStatement_1
open Fintype (card)

namespace PolynomialHeight

theorem prime_specialization_of_uniformizer (h_loc_6093 : tower_local_absolute_value_condition) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : quot_of_size_height_bound G)
    (hT : number_field_local_estimate_2 G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : Data_1 ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded_1 g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ Bounded_1 g (D.f i).1 ∧
      Bounded_1 g (D.f i).2)
    (exists_weighted_homogeneous_monic_relation : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded_1 g r → aeval D.y r = 0 →
        differentiable_on_fderiv_apply D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → differentiable_on_fderiv_apply D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * differentiable_on_fderiv_apply D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (weighted_family_absolute_value_bound w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              AffineRatioCover.log_residue_norm w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨continuous_matrix_eq, h_loc_6483, h_le_8637, h_loc_10188, h_loc_9902⟩ := absolute_value_extension_estimate hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans h_loc_6483
  have hom := D.numerator_denominator_homogeneous (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, Bounded_1 g (D.f i).1 ∧ Bounded_1 g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, Bounded_1 g' (D.rel l) := fun l => effective_form_bound_mono h_loc_6483 (D.bounded_relation_of_bounded_pair hg1 hp hpb l)
  have h_loc_6340 : card D.T ≤ g' := (D.card_parameter_set_le_cube hcard).trans h_le_8637
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x h_loc_6340 (exists_weighted_homogeneous_monic_relation.trans hgg') D.frame_coordinate_ne_zero
  have h_le_413 : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans h_loc_10188
  refine ⟨D.v V, fun r m hr hb h0 => D.directional_derivative_eq_zero V hV1 hr (effective_form_bound_mono hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases eva_108 : ∃ a, D.coordinate_weight V a ≠ 0
    · obtain ⟨a, ha⟩ := eva_108
      left
      refine ⟨a, D.b₀, ?_⟩
      have height_cons_one_le_sum : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.coordinate_weight V D.b₀ = 0
        rw [D.coordinate_weight_base_eq_zero hom V hV1 hrel, mul_zero]
      rw [height_cons_one_le_sum, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at eva_108
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast exists_weighted_homogeneous_monic_relation
      have global_bound_of_local_estimates : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.normalized_coordinate_eq_div_1, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.tangent_minor_cross_identity a hya)
          rw [← D.coordinate_weight_eq_minor V a hya, eva_108 a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.tangent_coordinate_eq_target] at h
            have h_loc_19600 : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [log_height_eq_finrank_mul_height_1]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' h_loc_19600
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => global_bound_of_local_estimates a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_loc_9902
      push_cast at hfin
      rw [← D.pivot_smul_normalized_eq, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (log_height_le_sum_1 _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i norm_inv_two_mul_i_le_one
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, norm_inv_two_mul_i_le_one⟩ with h | h
      · left
        have htan := D.tangent_1 hom V hV1 hrel ⟨.inr (.inr i), hi1, norm_inv_two_mul_i_le_one⟩
        intro heq
        apply h
        rw [htan]
        change (differentiable_on_fderiv_apply D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * differentiable_on_fderiv_apply D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans h_le_413
  · intro b k hb hk size
    by_cases eva_108 : ∃ a, D.coordinate_weight V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.prime_matrix_derivation_condition h_loc_6093 hom (fun j k => (hp j k).1) V hV1 hrel hD eva_108 b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.local_coordinate_height V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.local_coordinate_height V b k w.1 ≤ _
      have combined_bound_eq := hV3 a' b'
      have h_loc_695 : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast h_loc_10188
      have hH := D.exists_bounded_height_polynomial_data hom hQ hg1 hp hpb hι exists_weighted_homogeneous_monic_relation
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.card_parameter_set_le_cube hcard
      have h_ne_zero_173 : 0 ≤ logHeight D.y := logHeight_nonneg _
      have h_le_422 : (1 : ℝ) ≤ G g := by exact_mod_cast continuous_matrix_eq
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have h_ne_zero_861 : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have h_loc_20411 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have h_le_6888 : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff h_ne_zero_861]
        ring
      have h_le_3549 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have hlo_102 : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), h_loc_20411]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at eva_108
      have wed_100 : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.coordinate_weight V a = 0
        rw [eva_108 a, mul_zero]
      have log_height_le_of_size_bound : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (weighted_family_absolute_value_bound w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [wed_100]
        simp [weighted_family_absolute_value_bound, differentiable_on_fderiv_apply]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (log_height_le_of_size_bound w.1)).elim, ?_⟩
      simp only [log_height_le_of_size_bound, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          AffineRatioCover.log_residue_norm w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end PolynomialHeight

open PolynomialHeight in
theorem arithmetic_geometry_reduction_4 : arithmetic_scheme_condition_reduction := by
  intro h_loc_6093 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y exists_weighted_homogeneous_monic_relation hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact prime_specialization_of_uniformizer h_loc_6093 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf exists_weighted_homogeneous_monic_relation hD

end w_arith.ExtensionMatrices
