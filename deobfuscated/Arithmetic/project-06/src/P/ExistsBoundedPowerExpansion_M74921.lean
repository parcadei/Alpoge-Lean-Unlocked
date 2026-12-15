module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsAevalCompatibleSpecialization_M20419

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness (InvertibleGeneratorFrames)

namespace lift_target_condition

theorem polynomial_identity_of_degree_bounds {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have exists_weighted_homogeneous_monic_relation : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have hle_121 : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' exists_weighted_homogeneous_monic_relation hle_121
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def degreeBound_1 (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open prime_polynomial_data
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : ProjectiveImageCriterion γ s Φ B) {g : ℕ} (hg : projective_coset_condition g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (h_le_5751 : projective_ideal_condition 𝓜 I)
  (hc : graded_configuration_bound I c)
include hg h_le_5751 hc

theorem exists_bounded_power_expansion (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ degreeBound_1 g) ∧
      aeval (fun i => prime_polynomial_data.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * prime_polynomial_data.gen c 𝓜 x * exists_aeval_compatible_specialization c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => prime_polynomial_data.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * exists_aeval_compatible_specialization c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨h_loc_999, h_cont_42⟩, h_le_2620, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (h_le_2620 x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_le_2620 x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := polynomial_identity_of_degree_bounds 𝓜.W 𝓜.monic.1 g (fun k => (h_cont_42 k).1) (2 * g) g _ hq hE
  refine ⟨fun b => specialize_left_variables_2 c (r.coeff b), fun b => (total_degree_specialize_left_le c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold degreeBound_1; omega)
  · simp only [den, eval_specialize_left c 𝓜 h_le_5751 hc]
    have h1 : (𝓜.el x).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) * exists_aeval_compatible_specialization c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (relative_differential_annulus_bound c 𝓜) (exists_aeval_compatible_specialization c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [denominator_mul_gen_eq_eval, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, specialized_polynomial_eval_zero, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (relative_differential_annulus_bound c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def smooth_generator_frames : InvertibleGeneratorFrames Λ (SmoothCoordinateFrame c 𝓜) s (degreeBound_1 g) 𝓜.W.natDegree Φ B :=
  { prime_polynomial_data.smooth_generator_frames c 𝓜 h_le_5751 hc with
    deg := fun β => by
      have h1 := total_degree_specialize_left_le c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (specialize_left_variables_2 c (𝓜.P β)).totalDegree < degreeBound_1 g
      unfold degreeBound_1
      omega
    polynomial_eq_2 := by
      refine ⟨(prime_polynomial_data.smooth_generator_frames c 𝓜 h_le_5751 hc).polynomial_eq_2.1, ?_⟩
      have h1 := total_degree_specialize_left_le c 𝓜.dl
      have h2 := hg.2.1.1
      show (specialize_left_variables_2 c 𝓜.dl).totalDegree ≤ degreeBound_1 g
      unfold degreeBound_1
      omega
    table := exists_bounded_power_expansion c 𝓜 hg h_le_5751 hc }

theorem smooth_frame_algebra_condition : paired_frame_condition 𝓜 c (smooth_generator_frames c 𝓜 hg h_le_5751 hc) :=
  prime_polynomial_data.smooth_frame_algebra_condition c 𝓜 h_le_5751 hc

end Frame

theorem degree_bound_add_le_window {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : degreeBound_1 g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold degreeBound_1
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G b)

end lift_target_condition

open lift_target_condition in
theorem lift_target_condition_holds : lift_target_condition := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨degreeBound_1 g, 𝓜.W.natDegree, ?_, fun I h_le_5751 Λ _ c hc => ?_⟩
  · have h1 := degree_bound_add_le_window hG.1 g
    have h2 := le_lift_of_le_iterate hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨prime_polynomial_data.SmoothCoordinateFrame c 𝓜, inferInstance, inferInstance, smooth_generator_frames c 𝓜 hg h_le_5751 hc, smooth_frame_algebra_condition c 𝓜 hg h_le_5751 hc⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
