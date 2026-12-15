import P.IntegralOfIntegralAdjoin_M92176
import P.ExistsBoundAfterMatrixMap_M97574

section

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : period_coordinate_space (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → period_coordinate_space (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem real_pairing_nsmul_left (n : ℕ) (a b : period_coordinate_space (Fin g)) :
    real_pairing (n • a) b = n * real_pairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1]

theorem real_pairing_nsmul_right (n : ℕ) (a b : period_coordinate_space (Fin g)) :
    real_pairing a (n • b) = n * real_pairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_right_2]

theorem nsmul_inv_cast_smul {n : ℕ} (h : n ≠ 0) (a : period_coordinate_space (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace SeparatingFormFamily

theorem real_pairing_integral_of_mem_ker {a b : period_coordinate_space (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, real_pairing a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, real_pairing_period_vectors l l'⟩

theorem map_nsmul_zero_of_dvd {m n : ℕ} {a : period_coordinate_space (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem action_preserves_torsion_iff {a a' : period_coordinate_space (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem exists_action_preimage (σ : Γ) (a' : period_coordinate_space (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem LatticeThetaFunction.smul (h : X.LatticeThetaFunction F) (c : ℂ) : X.LatticeThetaFunction (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [period_operator_smul, h.2 l hl]⟩

theorem LatticeThetaFunction.stable_of_integral_pairing (h : X.LatticeThetaFunction F) {b : period_coordinate_space (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * real_pairing b l = z) :
    X.LatticeThetaFunction (ArithmeticLinearAlgebra.stable_of_integral_pairing 1 b F) := by
  refine ⟨h.1.stable_of_integral_pairing X.exi_130 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [phase_translate_comp, phase_translate_comp, add_comm,
    real_pairing_skew_2 _ b, real_pairing_nsmul_right, Nat.cast_ofNat, hz, complex_phase_eq_of_even_shift_1 z]
  push_cast
  ring

theorem LatticeThetaFunction.periodic_of_integral_pairing (h : X.LatticeThetaFunction F) {l y : period_coordinate_space (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * real_pairing l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [ArithmeticLinearAlgebra.stable_of_integral_pairing, real_pairing_nsmul_left, complex_phase_eq_of_even_shift_1 (t := 0) z (by
    norm_cast; push_cast; linarith), complex_phase_zero, one_mul] at e

theorem theta_value_is_lattice_theta : X.LatticeThetaFunction (theta_value_1 X.Ω) := by
  refine ⟨X.exi_130.period_matrix_level_one, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← period_lattice_vector_zsmul,
    X.exi_130.theta_parity_transformation, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem LatticeThetaFunction.weighted_frame_of_homogeneous_eval (h : X.LatticeThetaFunction F) : Wei_100 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem base_estimate_is_theta_function (b) : X.LatticeThetaFunction (X.base_estimate_of_norm_transform b) := by
  unfold base_estimate_of_norm_transform
  split_ifs with h
  · exact SeparatingFormFamily.theta_value_is_lattice_theta.stable_of_integral_pairing fun l hl => real_pairing_smul_left_1 _ l 16 ▸ h l hl
  · simpa using (SeparatingFormFamily.theta_value_is_lattice_theta (X := X)).smul 0

theorem eq_zero_of_lattice_vanishing_1 {r : ℕ} (h : Wei_100 (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.adjoint_orbit_denominator_bound X.exi_130 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (map_nsmul_zero_of_dvd ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, torsion_card_le_degree_pow, nsmul_inv_cast_smul h₀, X.exponent]

theorem exists_preimage_of_support_lift (σ : Γ) (M₀ : M ≠ 0) {x' : period_coordinate_space (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.mat_104 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.exists_action_preimage σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← action_preserves_torsion_iff ha, e, mul_smul, nsmul_inv_cast_smul h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, nsmul_inv_cast_smul h₀]

theorem mat_104.map_eq_of_torsion (h : X.mat_104 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, nsmul_inv_cast_smul h₀, hx]
  simpa only [nsmul_inv_cast_smul h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem mat_104.trans (h : X.mat_104 σ F F') (h' : X.mat_104 τ F' F'') :
    X.mat_104 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((action_preserves_torsion_iff ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem theta_lattice_scaling (hF : X.LatticeThetaFunction F) {n : ℕ} (n₀ : n ≠ 0)
    {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (theta_value_1 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (complex_phase (16 * real_pairing a b)) = complex_phase (16 * real_pairing
        (U a) (U b)))
    {β β' : period_coordinate_space (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * real_pairing (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * real_pairing (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (stable_of_integral_pairing 1 (32 • β) (theta_value_1 X.Ω) ((16 * m) • a)) = d * stable_of_integral_pairing 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have exists_log_in_span (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * real_pairing (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.exists_action_preimage σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← action_preserves_torsion_iff hy, nsmul_inv_cast_smul n₀, hl]
    obtain ⟨ν, finset_spec, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [real_pairing_nsmul_left, complex_phase_eq_of_even_shift_1 (t := 0) z (by norm_cast; push_cast; linarith),
      complex_phase_zero, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      integer_of_phase_two_mul_eq_one (r := 8 * real_pairing (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker ((action_preserves_torsion_iff e n).2 hβ) finset_spec
    obtain ⟨z₃, h₄⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker μ₀ hl
    obtain ⟨h_le_817, h₅⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker μ₀ finset_spec
    simp only [map_nsmul, hμ, hν, smul_add, nsmul_inv_cast_smul n₀, real_pairing_add_left,
      real_pairing_add_right_1, real_pairing_nsmul_left,
      real_pairing_nsmul_right, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_le_817), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨exists_log_in_span, fun m a a' hm ha e' => ?_⟩
  have a₀ := map_nsmul_zero_of_dvd ha hm
  obtain ⟨ν, finset_spec, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := exists_log_in_span μ μ₀
  obtain ⟨w, hw⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker finset_spec ((action_preserves_torsion_iff e' _).2 ha)
  have h₁ : stable_of_integral_pairing 1 (32 • β') F = stable_of_integral_pairing 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [phase_translate_comp, real_pairing_skew_2, real_pairing_nsmul_right,
      real_pairing_nsmul_right, complex_phase_eq_of_even_shift_1 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      complex_phase_zero, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.stable_of_integral_pairing exists_log_in_span).periodic_of_integral_pairing (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, finset_spec, smul_zero])
    (by
      rw [real_pairing_nsmul_right] at hw ⊢
      rw [real_pairing_nsmul_left]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [stable_of_integral_pairing, map_mul, mul_smul 16 m, real_pairing_nsmul_right 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem matrix_pair_compatibility_of_transform (σ : Γ) (b) :
    ∃ F', X.LatticeThetaFunction F' ∧ X.mat_104 σ (X.base_estimate_of_norm_transform b) F' := by
  unfold base_estimate_of_norm_transform
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (SeparatingFormFamily.theta_value_is_lattice_theta
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [derivation_coordinate_condition, real_pairing_smul_left_1] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (normalized_point_ne_zero X.exi_130 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : paired_residue_indices (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • residue_period_coordinates b) = 0 := by
    rw [mul_smul, nsmul_inv_cast_smul (by omega), mul_smul, residue_vector_eq_inv_smul_period,
      nsmul_inv_cast_smul N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * real_pairing (residue_period_coordinates c) l = z := by
    simpa only [real_pairing_smul_left_1] using residue_coordinates_derivation_condition
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • residue_period_coordinates b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • residue_period_coordinates c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * real_pairing (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 X.Ω) ((16 * m) • a)) =
        σ.1 (exi_109 2 X.Ω 0 c) / stable_of_integral_pairing 1 (32 • γ) F 0 * stable_of_integral_pairing 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := SeparatingFormFamily.theta_lattice_scaling ⟨h₁, h₂⟩ n₀ hU (map_nsmul_zero_of_dvd (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])
    have v := (SeparatingFormFamily.theta_lattice_scaling ⟨h₁, h₂⟩ n₀ hU (map_nsmul_zero_of_dvd (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [nsmul_inv_cast_smul (by omega)] at u v
    rw [smul_zero, ← period_coordinate_eval_eq X.exi_130] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (LatticeThetaFunction.stable_of_integral_pairing ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end SeparatingFormFamily

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : period_coordinate_space (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → period_coordinate_space (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace SeparatingFormFamily

theorem LatticeThetaFunction.add (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G) : X.LatticeThetaFunction (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [ArithmeticLinearAlgebra.stable_of_integral_pairing, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem mat_104.add (h : X.mat_104 σ F F') (h' : X.mat_104 σ G G') :
    X.mat_104 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem mat_104.smul (h : X.mat_104 σ F F') (c : ℂ) :
    X.mat_104 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem mat_104.symm (h : X.mat_104 σ F F') : X.mat_104 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem LatticeThetaFunction.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := eq_zero_of_lattice_vanishing_1 (h.add (h'.smul (-1))).weighted_frame_of_homogeneous_eval M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem mat_104.plane_interpolation_bound (h : X.mat_104 σ F F') (h' : X.mat_104 σ F F'')
    (t : X.LatticeThetaFunction F') (t' : X.LatticeThetaFunction F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := exists_preimage_of_support_lift σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def period_function_space_1 : Submodule ℂ (period_coordinate_space (Fin g) → ℂ) where
  carrier := {F | X.LatticeThetaFunction F ∧ ∀ σ : Γ, ∃ F', X.LatticeThetaFunction F' ∧ X.mat_104 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.LatticeThetaFunction 0 :=
      ⟨by simpa using X.exi_130.period_matrix_level_one.smul 0,
        fun l _ => funext fun a => by simp [stable_of_integral_pairing]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem exists_compatible_period (σ : Γ) (w : X.period_function_space_1) :
    ∃ w' : X.period_function_space_1, X.mat_104 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem exists_equivariant_period_action :
    ∃ a : Γ → X.period_function_space_1 →+ X.period_function_space_1, (∀ σ w, X.mat_104 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using exists_compatible_period (X := X)
  have u : ∀ σ (w w' : X.period_function_space_1), X.mat_104 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).plane_interpolation_bound h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem AlgebraicTorsionValues.equivariant_period_action (M₀ : M ≠ 0) (h : X.AlgebraicTorsionValues M B F)
    (e : X.mat_104 σ F F') :
    X.AlgebraicTorsionValues M B F' where
  is_algebraic_of_is_integral_adjoin n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_of_support_lift σ n₀ hx
    rw [e' _ _ e]
    exact (h.is_algebraic_of_is_integral_adjoin n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_of_support_lift σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end SeparatingFormFamily

theorem SeparatingFormFamily.norm_transform_of_stabilizer_fixed (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.finite_lattice_configuration M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.AlgebraicTorsionValues M B (c • X.base_estimate_of_norm_transform b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → period_coordinate_space (Fin g) → ℂ, X.TranslationInvariantForms ψ ∧
      ∀ i, X.AlgebraicTorsionValues M (submodule_bound_of_finite_ring_bounds B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := exists_action_extension h.orbit
  obtain ⟨a, ha, mul, lin⟩ := exists_equivariant_period_action (X := X)
  let w : paired_residue_indices (Fin g) (16 * k) → X.period_function_space_1 := fun b =>
    c • ⟨X.base_estimate_of_norm_transform b, base_estimate_is_theta_function b, fun σ => matrix_pair_compatibility_of_transform σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).map_eq_of_torsion M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : paired_residue_indices (Fin g) (16 * k) × Fin r → X.period_function_space_1 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (paired_residue_indices (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.AlgebraicTorsionValues M B (a (s j) (w b)).1 :=
    fun b j => (low b).equivariant_period_action M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.period_function_space_1.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.base_estimate_of_norm_transform b = c⁻¹ • X.period_function_space_1.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).is_algebraic_of_null_ratios.pow _).mul ((lw _ j).is_algebraic_of_is_integral_adjoin n x n₀ hx)
  · beta_reduce
    rw [val]
    exact ArithmeticComplexityBounds.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end NumberFieldEmbeddings_1

end
