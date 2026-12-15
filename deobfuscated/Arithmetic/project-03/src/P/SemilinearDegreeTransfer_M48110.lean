import P.SemilinearDegreeTransfer_M02351
import P.MemPeriodRelationIdealIff_M63178

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def semilinear_degree_transfer (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem semilinear_degree_add (l m : (Fin g → ℤ) × (Fin g → ℤ)) : semilinear_degree_transfer n (l + m) = semilinear_degree_transfer n l + semilinear_degree_transfer n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem degree_transfer_smul (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : semilinear_degree_transfer n (e • l) = e • semilinear_degree_transfer n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem theta_family_eq_transfer (z : Fin g → ℂ) (c : Der_100 g M) :
    twisted_theta_family M n Ω z c = theta_lattice_term M Ω z (semilinear_degree_transfer n (AdjointGeneratingTriple.up c)) :=
  congrArg (theta_lattice_term M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem theta_translate_period_1 (hM : M ≠ 0) (h : Adj_101 Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_lattice_term M Ω (z + eve_101 Ω (torsion_card_le_degree_pow M ((M : ℤ) • (0, (M : ℤ) • m)))) l = theta_lattice_term M Ω z l := by
  have e : complex_of_rooted_direction_system (torsion_card_le_degree_pow M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [complex_of_rooted_direction_system, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier]
  rw [orbit_approximation_theta_term h, theta_lattice_term_add_level_smul hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (is_primitive_root_ex_two_div_square hM).zpow_eq_one]
  simp [AdjointGeneratingTriple.ex_zero_2]

private theorem eval_theta_eq_zero_of_orbit (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : Adj_101 Ω)
    {G : MvPolynomial (Der_100 g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (twisted_theta_family M n Ω (eve_101 Ω (torsion_card_le_degree_pow (M * k) (semilinear_degree_transfer n a)))) G = 0) (z : Fin g → ℂ) :
    eval (twisted_theta_family M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := theta_series_specialization (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (twisted_theta_family M n Ω (eve_101 Ω a)) G =
      d * eval (fun c => ε c * complex_relation_coefficient (σ c) * exi_109 M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (eval_smul_of_homogeneous_ternary hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * complex_relation_coefficient (σ c) * exi_109 M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (Wei_100.eval (w := 1) (fun c => (Wei_100.const (ε c * complex_relation_coefficient (σ c))).mul
      (weighted_frame_generic_point h h₂ (σ c))) hG).adjoint_orbit_denominator_bound h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (torsion_card_le_degree_pow (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : torsion_card_le_degree_pow (M * k) l =
        torsion_card_le_degree_pow (M * k) (semilinear_degree_transfer n (l.1, u • l.2)) + torsion_card_le_degree_pow M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, semilinear_degree_transfer]
      · simp only [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, semilinear_degree_transfer, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, scale_estimate_add, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => theta_translate_period_1 hM h _ _ _)
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem adjoint_orbit_of_coprime (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : Der_100 g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → Der_100 g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → Adj_101 Ω → is_etale_polynomial_presentation s y (twisted_theta_family (M * k) n Ω 0) →
        is_etale_polynomial_presentation s (x 0) (twisted_theta_family M n Ω 0) ∧ ∀ G : MvPolynomial (Der_100 g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (twisted_theta_family M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using AdjointGeneratingTriple.dist_le_of_rare_residue_error (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = AdjointGeneratingTriple.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((AdjointGeneratingTriple.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (AdjointGeneratingTriple.up c).2)) * Y ((k : ℤ) • AdjointGeneratingTriple.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, infinite_place_bounds_1, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : theta_lattice_term (M * k) Ω 0 (semilinear_degree_transfer n l) = κ * s (Y l) := by
    rw [hm l, semilinear_degree_add, degree_transfer_smul, theta_lattice_term_add_level_smul N₀, ← theta_family_eq_transfer, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [semilinear_degree_transfer, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : is_etale_polynomial_presentation s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (AdjointGeneratingTriple.up c).2)) * Y ((k : ℤ) • AdjointGeneratingTriple.up c + a))
      (twisted_theta_family M n Ω (eve_101 Ω (torsion_card_le_degree_pow (M * k) (semilinear_degree_transfer n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = torsion_card_le_degree_pow (M * k) (semilinear_degree_transfer n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero (-(complex_of_rooted_direction_system u.1 ⬝ᵥ (Ω *ᵥ complex_of_rooted_direction_system u.1 + 2 • (0 + complex_of_rooted_direction_system u.2))))) infinite_place_bounds_1, funext fun c => ?_⟩
    rw [theta_family_eq_transfer, ← theta_term_scale hk, ← zero_add (eve_101 Ω _), orbit_approximation_theta_term h, ← degree_transfer_smul,
      ← semilinear_degree_add, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [semilinear_degree_transfer, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => eval_theta_eq_zero_of_orbit hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [semilinear_degree_transfer, torsion_card_le_degree_pow, Prod.mk_zero_zero, AdjointGeneratingTriple.lattice_embedding_zero, eve_101,
      show complex_of_rooted_direction_system (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (eve_101 Ω (torsion_card_le_degree_pow (M * k) (semilinear_degree_transfer n a)))
    rwa [hd, eval_smul_of_homogeneous_ternary hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, eval_smul_of_homogeneous_ternary hG, e, mul_zero]

end NumberFieldEmbeddings_1
