import P.SeparatingFormFamily_M56965
import P.AdjointOrbitDenominatorBound_M88036

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem sym_nsmul_left (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_smul_left]

theorem sym_nsmul_right (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_smul_right_2]

theorem nsmul_inv_cast_smul {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace SeparatingFormFamily

theorem sym_integral_on_kernel {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, AdjointGeneratingTriple.sym_lattice_embedding l l'⟩

theorem map_nsmul_zero_of_dvd {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem action_preserves_torsion_iff {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem exists_action_preimage (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem LatticeThetaFunction.smul (h : X.LatticeThetaFunction F) (c : ℂ) : X.LatticeThetaFunction (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [AdjointGeneratingTriple.valuation_polynomial_smul, h.2 l hl]⟩

theorem LatticeThetaFunction.trdeg_of_independent_coordinate_polynomials (h : X.LatticeThetaFunction F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.LatticeThetaFunction (trdeg_of_independent_coordinate_polynomials 1 b F) := by
  refine ⟨h.1.trdeg_of_independent_coordinate_polynomials X.exi_130 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [period_uniformization_comp, period_uniformization_comp, add_comm, AdjointGeneratingTriple.sym_skew _ b, sym_nsmul_right, Nat.cast_ofNat, hz, AdjointGeneratingTriple.ex_eq_of_sub_even z]
  push_cast
  ring

theorem LatticeThetaFunction.periodic_of_integral_pairing (h : X.LatticeThetaFunction F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, sym_nsmul_left, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) z (by norm_cast; push_cast; linarith), AdjointGeneratingTriple.ex_zero_2, one_mul] at e

theorem automorphic_norm_lattice_theta_function : X.LatticeThetaFunction (EvenAutomorphicFunctionConditions X.Ω) := by
  refine ⟨X.exi_130.integral_of_derivation_valuation_bounds, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← AdjointGeneratingTriple.period_pair_smul_1, X.exi_130.lattice_action_eq_sign_smul, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem LatticeThetaFunction.weighted_frame_of_homogeneous_eval (h : X.LatticeThetaFunction F) : Wei_100 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem base_estimate_is_theta_function (b) : X.LatticeThetaFunction (X.base_estimate_of_norm_transform b) := by
  unfold base_estimate_of_norm_transform
  split_ifs with h
  · exact automorphic_norm_lattice_theta_function.trdeg_of_independent_coordinate_polynomials fun l hl => AdjointGeneratingTriple.sym_smul_left _ l 16 ▸ h l hl
  · simpa using (automorphic_norm_lattice_theta_function (X := X)).smul 0

theorem eq_zero_of_lattice_vanishing_1 {r : ℕ} (h : Wei_100 (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.adjoint_orbit_denominator_bound X.exi_130 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (map_nsmul_zero_of_dvd ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, torsion_card_le_degree_pow, nsmul_inv_cast_smul h₀, X.exponent]

theorem exists_preimage_of_support_lift (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.mat_104 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.exists_action_preimage σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← action_preserves_torsion_iff ha, e, mul_smul, nsmul_inv_cast_smul h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, nsmul_inv_cast_smul h₀]

theorem mat_104.map_eq_of_torsion (h : X.mat_104 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, nsmul_inv_cast_smul h₀, hx]
  simpa only [nsmul_inv_cast_smul h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem mat_104.trans (h : X.mat_104 σ F F') (h' : X.mat_104 τ F' F'') : X.mat_104 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((action_preserves_torsion_iff ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem automorphic_norm_scaling_3 (hF : X.LatticeThetaFunction F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (EvenAutomorphicFunctionConditions X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • β) (EvenAutomorphicFunctionConditions X.Ω) ((16 * m) • a)) = d * ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have exists_log_in_span (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.exists_action_preimage σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← action_preserves_torsion_iff hy, nsmul_inv_cast_smul n₀, hl]
    obtain ⟨ν, finset_spec, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [sym_nsmul_left, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) z (by norm_cast; push_cast; linarith), AdjointGeneratingTriple.ex_zero_2, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := exists_int_of_ex_two_mul_eq_one (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := sym_integral_on_kernel ((action_preserves_torsion_iff e n).2 hβ) finset_spec
    obtain ⟨z₃, h₄⟩ := sym_integral_on_kernel μ₀ hl
    obtain ⟨h_le_817, h₅⟩ := sym_integral_on_kernel μ₀ finset_spec
    simp only [map_nsmul, hμ, hν, smul_add, nsmul_inv_cast_smul n₀, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_add_right_1, sym_nsmul_left,
      sym_nsmul_right, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_le_817), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨exists_log_in_span, fun m a a' hm ha e' => ?_⟩
  have a₀ := map_nsmul_zero_of_dvd ha hm
  obtain ⟨ν, finset_spec, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := exists_log_in_span μ μ₀
  obtain ⟨w, hw⟩ := sym_integral_on_kernel finset_spec ((action_preserves_torsion_iff e' _).2 ha)
  have h₁ : ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • β') F = ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [period_uniformization_comp, AdjointGeneratingTriple.sym_skew, sym_nsmul_right, sym_nsmul_right, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (-z) (by norm_cast; push_cast; linarith),
      AdjointGeneratingTriple.ex_zero_2, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.trdeg_of_independent_coordinate_polynomials exists_log_in_span).periodic_of_integral_pairing (l := m • ν) (z := 128 * w) (by rw [map_nsmul, finset_spec, smul_zero])
    (by rw [sym_nsmul_right] at hw ⊢; rw [sym_nsmul_left]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, map_mul, mul_smul 16 m, sym_nsmul_right 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem matrix_pair_compatibility_of_transform (σ : Γ) (b) : ∃ F', X.LatticeThetaFunction F' ∧ X.mat_104 σ (X.base_estimate_of_norm_transform b) F' := by
  unfold base_estimate_of_norm_transform
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (automorphic_norm_lattice_theta_function (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [derivation_coordinate_condition, AdjointGeneratingTriple.sym_smul_left] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (normalized_point_ne_zero X.exi_130 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : FiniteRelationWitnesses (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • field_range_le_of_ratios_generate b) = 0 := by
    rw [mul_smul, nsmul_inv_cast_smul (by omega), mul_smul, AdjointGeneratingTriple.integral_generator_mod_prime, nsmul_inv_cast_smul N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (field_range_le_of_ratios_generate c) l = z := by
    simpa only [AdjointGeneratingTriple.sym_smul_left] using derivation_coordinate_scaled_bound (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • field_range_le_of_ratios_generate b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • field_range_le_of_ratios_generate c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions X.Ω) ((16 * m) • a)) =
        σ.1 (exi_109 2 X.Ω 0 c) / ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • γ) F 0 * ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := automorphic_norm_scaling_3 ⟨h₁, h₂⟩ n₀ hU (map_nsmul_zero_of_dvd (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])
    have v := (automorphic_norm_scaling_3 ⟨h₁, h₂⟩ n₀ hU (map_nsmul_zero_of_dvd (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [nsmul_inv_cast_smul (by omega)] at u v
    rw [smul_zero, ← generic_point_eq_orbit_eval X.exi_130] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (LatticeThetaFunction.trdeg_of_independent_coordinate_polynomials ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end SeparatingFormFamily

end NumberFieldEmbeddings_1
