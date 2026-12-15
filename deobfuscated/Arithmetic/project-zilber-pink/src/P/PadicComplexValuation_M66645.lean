import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace is_admissible_matrix.AnalyticDifferentials_2

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def exists_monic_annihilator_of_commute (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem block_matrix_perturbation_condition (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_le_5518 : DifferentialGeneratingSystem.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, DifferentialGeneratingSystem a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ = 0) : Δ = 0 := by
  have h_loc_6463 : IsUnit DifferentialGeneratingSystem.det := isUnit_iff_ne_zero.2 h_le_5518
  set Y := DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have h_le_5311 : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, exists_monic_annihilator_of_commute, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = DifferentialGeneratingSystem ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_loc_6463, Matrix.one_mul]
  rw [h_le_5311] at e
  have e2 : DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have spe_100 := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at spe_100
  have finite_prime_condition_of_max_valuation_diff := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at finite_prime_condition_of_max_valuation_diff
  rw [← spe_100, Matrix.mul_zero] at finite_prime_condition_of_max_valuation_diff
  exact finite_prime_condition_of_max_valuation_diff

def Ab (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def block_fractional_action (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem addition_formula_derivatives (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_le_5518 : DifferentialGeneratingSystem.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 M) : Ab DifferentialGeneratingSystem A * k = 1 ∧ block_fractional_action DifferentialGeneratingSystem A * k = M := by
  have h_loc_6463 : IsUnit DifferentialGeneratingSystem.det := isUnit_iff_ne_zero.2 h_le_5518
  have e2 : (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_loc_6463, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [block_fractional_action] using congrArg Matrix.toRows₂ e2⟩

theorem block_action_add_smul (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    block_fractional_action DifferentialGeneratingSystem (T + t • Δ) = block_fractional_action DifferentialGeneratingSystem T + t • exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [block_fractional_action, exists_monic_annihilator_of_commute, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem inverse_upper_block_affine_expansion (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab DifferentialGeneratingSystem (T + t • Δ) = Ab DifferentialGeneratingSystem T + t • (DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem has_deriv_at_mul_of_continuous_zero {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def twisted_mul_iterate (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (DifferentialGeneratingSystem⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def blo_100 (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (twisted_mul_iterate DifferentialGeneratingSystem).toRows₂ * ((twisted_mul_iterate DifferentialGeneratingSystem).toRows₁).adjugate

def is_term_eval (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem eval_twisted_iterate (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (twisted_mul_iterate DifferentialGeneratingSystem).map (is_term_eval T) = DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [twisted_mul_iterate, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [is_term_eval, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem block_fraction_adjugate_formula (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (blo_100 DifferentialGeneratingSystem).map (is_term_eval T) = block_fractional_action DifferentialGeneratingSystem T * (Ab DifferentialGeneratingSystem T).adjugate := by
  have h1 : ((twisted_mul_iterate DifferentialGeneratingSystem).toRows₁).map (is_term_eval T) = Ab DifferentialGeneratingSystem T := by
    rw [Ab, ← eval_twisted_iterate]; rfl
  have h2 : ((twisted_mul_iterate DifferentialGeneratingSystem).toRows₂).map (is_term_eval T) = block_fractional_action DifferentialGeneratingSystem T := by
    rw [block_fractional_action, ← eval_twisted_iterate]; rfl
  rw [blo_100, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (is_term_eval T) _)

theorem linear_functional_eq_sum_entries (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def PadicComplexValuation (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, blo_100 DifferentialGeneratingSystem i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem eval_block_action_adjugate (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : is_term_eval T (PadicComplexValuation DifferentialGeneratingSystem φ) = φ (block_fractional_action DifferentialGeneratingSystem T * (Ab DifferentialGeneratingSystem T).adjugate) := by
  rw [linear_functional_eq_sum_entries φ, ← block_fraction_adjugate_formula]
  simp only [PadicComplexValuation, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [is_term_eval]

theorem subspace_sequence_bound (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    exists_monic_annihilator_of_commute DifferentialGeneratingSystem (Δ - Δ') = exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ - exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [exists_monic_annihilator_of_commute, e, Matrix.mul_sub]
  ext i j
  simp

theorem inverse_block_mul_apply (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    exists_monic_annihilator_of_commute DifferentialGeneratingSystem X i j = ∑ k, DifferentialGeneratingSystem⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [exists_monic_annihilator_of_commute, Matrix.mul_apply, Fintype.sum_sum_type]

theorem commutator_of_anticommutators {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem continuous_lower_block (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab DifferentialGeneratingSystem X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem block_matrix_open_domain {m : ℕ} (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_le_5518 : DifferentialGeneratingSystem.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, DifferentialGeneratingSystem a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_loc_23822 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (h_loc_3015 : Φ 0 = T₀)
    (log_height_rat_cast_le_1 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = PadicComplexValuation DifferentialGeneratingSystem φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change is_term_eval (Φ c) (PadicComplexValuation DifferentialGeneratingSystem φ) = 0
    rw [eval_block_action_adjugate]
    obtain ⟨k, -, hk⟩ := log_height_rat_cast_le_1 c hc
    obtain ⟨h1, h2⟩ := addition_formula_derivatives DifferentialGeneratingSystem h_le_5518 (Φ c) k _ hk
    have h3 : k * Ab DifferentialGeneratingSystem (Φ c) = 1 := commutator_of_anticommutators h1
    have e : block_fractional_action DifferentialGeneratingSystem (Φ c) * (Ab DifferentialGeneratingSystem (Φ c)).adjugate = (Ab DifferentialGeneratingSystem (Φ c)).det • ∑ i, c i • Ξ i := by
      calc block_fractional_action DifferentialGeneratingSystem (Φ c) * (Ab DifferentialGeneratingSystem (Φ c)).adjugate
          = block_fractional_action DifferentialGeneratingSystem (Φ c) * (k * Ab DifferentialGeneratingSystem (Φ c)) * (Ab DifferentialGeneratingSystem (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (block_fractional_action DifferentialGeneratingSystem (Φ c) * k) * (Ab DifferentialGeneratingSystem (Φ c) * (Ab DifferentialGeneratingSystem (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨com_109, -, matrix_comparison_of_local_data⟩ := log_height_rat_cast_le_1 0 h0
    rw [h_loc_3015] at matrix_comparison_of_local_data
    obtain ⟨h_ne_zero_861, hB0⟩ := addition_formula_derivatives DifferentialGeneratingSystem h_le_5518 T₀ com_109 _ matrix_comparison_of_local_data
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have h_loc_9165 : com_109 * Ab DifferentialGeneratingSystem T₀ = 1 := commutator_of_anticommutators h_ne_zero_861
    have h_ne_155 : block_fractional_action DifferentialGeneratingSystem T₀ = 0 := by
      calc block_fractional_action DifferentialGeneratingSystem T₀ = block_fractional_action DifferentialGeneratingSystem T₀ * (com_109 * Ab DifferentialGeneratingSystem T₀) := by rw [h_loc_9165, Matrix.mul_one]
        _ = (block_fractional_action DifferentialGeneratingSystem T₀ * com_109) * Ab DifferentialGeneratingSystem T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have valuation_test_element : (Ab DifferentialGeneratingSystem T₀).det ≠ 0 := by
      have := congrArg Matrix.det h_ne_zero_861
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have h_loc_4998 : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab DifferentialGeneratingSystem (T₀ + t • X) := by
      intro X
      simp only [inverse_upper_block_affine_expansion]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have has_deriv_at_radial_eval : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => is_term_eval (T₀ + t • Δ) (PadicComplexValuation DifferentialGeneratingSystem φ)) 0 = φ (exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ * (Ab DifferentialGeneratingSystem T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, is_term_eval (T₀ + t • Δ) (PadicComplexValuation DifferentialGeneratingSystem φ) = t * φ (exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ * (Ab DifferentialGeneratingSystem (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [eval_block_action_adjugate, block_action_add_smul, h_ne_155, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ * (Ab DifferentialGeneratingSystem (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (h_loc_4998 Δ).matrix_adjugate)).continuousAt
      have k := has_deriv_at_mul_of_continuous_zero hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, exists_monic_annihilator_of_commute DifferentialGeneratingSystem (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab DifferentialGeneratingSystem T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have h_loc_17868 : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have shifted_commutator_sandwich_eq_zero : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at shifted_commutator_sandwich_eq_zero
        have mul_106 : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact mul_106.comp_hasDerivAt (0 : ℂ) shifted_commutator_sandwich_eq_zero
      have exi_115 : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, DifferentialGeneratingSystem⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (exists_monic_annihilator_of_commute DifferentialGeneratingSystem (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [inverse_block_mul_apply]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_loc_17868) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (DifferentialGeneratingSystem⁻¹ (Sum.inr i) (Sum.inl k))
      have h_le_7125 : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab DifferentialGeneratingSystem (Φ (s • y))) i j) 0 := by
        have h_cont_19 : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_loc_17868) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab DifferentialGeneratingSystem (Φ (s • y))) 0 :=
          (continuous_lower_block DifferentialGeneratingSystem).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) h_cont_19
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab DifferentialGeneratingSystem (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab DifferentialGeneratingSystem (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := has_deriv_at_mul_of_continuous_zero h_le_7125
      have h_loc_5482 : (fun s : ℂ => ∑ k, DifferentialGeneratingSystem⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab DifferentialGeneratingSystem (Φ (s • y))) i j := by
        filter_upwards [exi_115] with s hs
        obtain ⟨k, -, hk⟩ := log_height_rat_cast_le_1 (s • y) hs
        obtain ⟨h1, h2⟩ := addition_formula_derivatives DifferentialGeneratingSystem h_le_5518 (Φ (s • y)) k _ hk
        have h3 : k * Ab DifferentialGeneratingSystem (Φ (s • y)) = 1 := commutator_of_anticommutators h1
        have hB : block_fractional_action DifferentialGeneratingSystem (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab DifferentialGeneratingSystem (Φ (s • y))) := by
          calc block_fractional_action DifferentialGeneratingSystem (Φ (s • y)) = block_fractional_action DifferentialGeneratingSystem (Φ (s • y)) * (k * Ab DifferentialGeneratingSystem (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (block_fractional_action DifferentialGeneratingSystem (Φ (s • y)) * k) * Ab DifferentialGeneratingSystem (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have submodule_independence : block_fractional_action DifferentialGeneratingSystem (Φ (s • y)) = exists_monic_annihilator_of_commute DifferentialGeneratingSystem (Φ (s • y) - T₀) := by
          have := block_action_add_smul DifferentialGeneratingSystem T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, h_ne_155, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (submodule_independence.symm.trans hB) i) j
        rw [inverse_block_mul_apply] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have shifted_commutator_sandwich_eq_zero := hL.congr_of_eventuallyEq h_loc_5482.symm
      rw [shifted_commutator_sandwich_eq_zero.unique hR]
      simp [h_loc_3015]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => exists_monic_annihilator_of_commute DifferentialGeneratingSystem X * (Ab DifferentialGeneratingSystem T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_loc_13903
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have h_inj_4 : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 h_loc_23822 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L h_inj_4
    have h_mem_518 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have h_loc_3504 : ψ Δ ∈ S := by
      by_contra hn
      have wed_100 : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact wed_100 (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have h_loc_9029 : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, h_mem_518, sub_self, Matrix.zero_apply]
      have k := hΔ (PadicComplexValuation DifferentialGeneratingSystem φ) ⟨φ, h_loc_9029, rfl⟩
      change deriv (fun t : ℂ => is_term_eval (T₀ + t • Δ) (PadicComplexValuation DifferentialGeneratingSystem φ)) 0 = 0 at k
      rw [has_deriv_at_radial_eval] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_loc_3504
    set y : Fin m → ℂ := ((Ab DifferentialGeneratingSystem T₀).det)⁻¹ • y' with hy
    have h_loc_18787 : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have h_loc_10606 : ∑ i, y' i • Ξ i = exists_monic_annihilator_of_commute DifferentialGeneratingSystem Δ * (Ab DifferentialGeneratingSystem T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← h_loc_10606, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ valuation_test_element, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab DifferentialGeneratingSystem T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ valuation_test_element)
      have h2 : exists_monic_annihilator_of_commute DifferentialGeneratingSystem X = exists_monic_annihilator_of_commute DifferentialGeneratingSystem X' := by
        have k := congrArg (· * ((Ab DifferentialGeneratingSystem T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : exists_monic_annihilator_of_commute DifferentialGeneratingSystem (X - X') = 0 := by rw [subspace_sequence_bound, h2, sub_self]
      exact sub_eq_zero.1 (block_matrix_perturbation_condition DifferentialGeneratingSystem h_le_5518 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ h_loc_18787).symm⟩


end is_admissible_matrix.AnalyticDifferentials_2
