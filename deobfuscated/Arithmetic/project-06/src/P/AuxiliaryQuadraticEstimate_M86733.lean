import P.ExistsSmallNonzeroLinearCombination_M16284
import P.ArithmeticDegreeBoundSpec_M91550

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D translated_modular_norm w_arith.D.ArithmeticCoordinateBounds

variable {F : Type} [Field F] [NumberField F]

theorem auxiliary_quadratic_estimate {μ h X Z M U₂ U₁ : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h) (h_loc_4242 : μ * Real.exp h ≤ 2 * X)
    (h_loc_20584 : X ≤ 3 * μ * Real.exp h) (int_109 : Z ≤ 2 * X) (hM : M ≤ 9 * μ ^ 2) (hU₂ : U₂ ≤ μ * X) (h_diff : 0 ≤ Z)
    (hU₁ : U₁ * X ≤ M + U₂ * Z) : U₁ ≤ (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h := by
  have h_le_7546 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hX : 0 < X := by nlinarith [Real.exp_pos h]
  have a1 : 9 * μ ^ 2 ≤ 18 * μ * X := by nlinarith
  have a2 : U₂ * Z ≤ μ * X * (2 * X) := mul_le_mul hU₂ int_109 h_diff (by nlinarith)
  have h2 : U₁ * X ≤ (18 * μ + 2 * μ * X) * X := by nlinarith
  have h3 := le_of_mul_le_mul_right h2 hX
  have evr_100 : 2 * μ * X ≤ 2 * μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h_loc_20584 (by linarith)
  have blm_100 : 18 * μ ≤ 18 * μ ^ 2 * Real.exp h := by nlinarith
  nlinarith

theorem integral_coordinates_height_estimate (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) {μ h E : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h)
    (hE : 1 ≤ E) (h3μ : 3 * μ ≤ Real.exp (2 * E)) (x z m₀ u₁ finite_index_system_data : 𝓞 F) (hz : (z : F) = t * x)
    (hxw : ∀ w : InfinitePlace F, μ * Real.exp h ≤ 2 * w (x : F) ∧ w (x : F) ≤ 3 * μ * Real.exp h)
    (h_loc_24055 : ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * μ ^ 2 ∧ w (finite_index_system_data : F) ≤ μ * w (x : F))
    (hrel : m₀ = u₁ * x + finite_index_system_data * z) :
    lie_hom_of_commutator x ≤ h + 2 * E ∧ lie_hom_of_commutator z ≤ h + 2 * E + 1 ∧ lie_hom_of_commutator m₀ ≤ 4 * E ∧ lie_hom_of_commutator u₁ ≤ h + 4 * E + 2 ∧ lie_hom_of_commutator finite_index_system_data ≤ h + 4 * E := by
  have h_loc_21482 := Real.exp_pos h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_le_3914 := six_le_exp_two
  have submodule_criterion_eq : (3 * μ) * (3 * μ) ≤ Real.exp (4 * E) := by
    have := mul_le_mul h3μ h3μ (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show 2 * E + 2 * E = 4 * E by ring] at this
  have hzt : ∀ w : InfinitePlace F, w (z : F) ≤ 2 * w (x : F) := by
    intro w
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right (ht w) (apply_nonneg w _)
  have hxW : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * E) := by
    intro w
    rw [Real.exp_add]
    have h1 := (hxw w).2
    have h2 := mul_le_mul_of_nonneg_right h3μ h_loc_21482.le
    linarith
  refine ⟨w_arith.F.height_le_of_infinite_places x _ (by linarith) hxW, w_arith.F.height_le_of_infinite_places z _ (by linarith) fun w => ?_,
    w_arith.F.height_le_of_infinite_places m₀ _ (by linarith) fun w => ?_, w_arith.F.height_le_of_infinite_places u₁ _ (by linarith) fun w => ?_,
    w_arith.F.height_le_of_infinite_places finite_index_system_data _ (by linarith) fun w => ?_⟩
  · rw [Real.exp_add (h + 2 * E)]
    have h1 := hzt w
    have h2 := hxW w
    have h3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (h + 2 * E)).le
    linarith
  · have := (h_loc_24055 w).1
    nlinarith
  · have e : (u₁ : F) * x = m₀ - finite_index_system_data * z := by rw [hrel]; push_cast; ring
    have h1 : w (u₁ : F) * w (x : F) ≤ w (m₀ :      F) + w (finite_index_system_data : F) * w (z : F) := by
      rw [← map_mul, e]
      refine (AbsoluteValue.sub_le_add _ _ _).trans ?_
      rw [map_mul]
      exact le_rfl
    have h4 := auxiliary_quadratic_estimate hμ hh (hxw                   w).1 (hxw w).2 (hzt w) (h_loc_24055 w).1 (h_loc_24055 w).2 (apply_nonneg w _) h1
    have h5 : (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h ≤ Real.exp 2 * Real.exp (4 * E) * Real.exp h := by
      have := mul_le_mul (by linarith : (8 / 3      : ℝ) ≤ Real.exp 2) submodule_criterion_eq (by positivity) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right this h_loc_21482.le
    have e2 : Real.exp (h + 4 * E + 2) = Real.exp   2 * Real.exp (4 * E) * Real.exp h := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e2]
    linarith
  · rw [Real.exp_add]
    have h1 := (h_loc_24055 w).2
    have h2 := (hxw w).2
    have h3 : μ * w (x : F) ≤ μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right submodule_criterion_eq h_loc_21482.le
    nlinarith

theorem log_house_bilinear_relation_coeff_le (m₀ : 𝓞 F) (m : Fin 5 →₀ ℕ) :
    lie_hom_of_commutator ((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) (𝓞 F)).coeff m) ≤ lie_hom_of_commutator m₀ + 2 := by
  have h_loc_18094 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h_loc_12064 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
      𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · rw [MvPolynomial.coeff_X]
      split_ifs
      · simpa using h_loc_18094.le
      · simp [NumberField.house]
    · simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
      house ((m₀ : 𝓞 F) : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · simp [NumberField.house]
  have h_le_3312 := house_le_exp_height m₀
  have hlo_200 : 0 ≤ lie_hom_of_commutator m₀ := Real.log_nonneg (le_max_left _ _)
  have h_le_3914 := six_le_exp_two
  have e0 : 1 ≤ Real.exp (lie_hom_of_commutator m₀) := Real.one_le_exp hlo_200
  have finite_prime_condition_of_max_valuation_diff : 6 * Real.exp (lie_hom_of_commutator m₀) ≤ Real.exp 2 * Real.exp (lie_hom_of_commutator m₀) :=
    mul_le_mul_of_nonneg_right h_le_3914 (Real.exp_pos _).le
  have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
      MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤ Real.exp (lie_hom_of_commutator m₀ + 2) := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    push_cast
    calc _ ≤ house _ + house _ + house _ := by
          refine (house_sub_le_2 _ _).trans ?_
          gcongr
          exact house_sub_le_2 _ _
      _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_loc_12064 3 0, h_loc_12064 4 2]
      _ ≤ Real.exp 2 * Real.exp (lie_hom_of_commutator m₀) := by linarith
      _ = Real.exp (lie_hom_of_commutator m₀ + 2) := by rw [← Real.exp_add, add_comm]
  exact generator_bound_of_house_le _ (by linarith) hb

theorem log_house_reindex_block_coeff_le {a N : ℕ} {Λ : ℝ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N G) (hΛ : 0 ≤ Λ)
    (hs : ∀ i m, lie_hom_of_commutator ((G.coeff i).coeff m) ≤ Λ) (m : Fin 5 →₀ ℕ) : lie_hom_of_commutator ((reindex_block_relation G).coeff m) ≤ N + Λ := by
  have hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (house_le_exp_height _).trans (Real.exp_le_exp.2 (hs i m))
  have hb := house_reindexed_block_coeff_le hG (Real.exp_pos Λ).le hc m
  have hb' : house (((reindex_block_relation G).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
    refine hb.trans ?_
    rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (N : ℝ)]
  exact generator_bound_of_house_le _ (by positivity) hb'

theorem log_house_le_of_house_bound {a N : ℕ} {Λ B : ℝ} (y : 𝓞 F) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hy : house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * Real.exp B ^ a)) :
    lie_hom_of_commutator y ≤ N + a * N + Λ + a * B := by
  have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * B) := by
    refine hy.trans ?_
    have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
    have spe_100 : Real.exp B ^ a = Real.exp (a * B) := (Real.exp_nat_mul _ _).symm
    rw [spe_100]
    calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * B))
        ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * B)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  exact generator_bound_of_house_le _ (by positivity) hb

end w_arith.AllDegreesForm_1
