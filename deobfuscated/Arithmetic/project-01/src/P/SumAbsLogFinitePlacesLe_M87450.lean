import P.CoefficientNormEstimate_M19542
import P.ExistsIntegralAdjointSeparator_M20730
import P.LevelSubgroupOfMatrixAndPolynomial_M71871
import P.PairedFrameBoundOfDet_M92506

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.FiniteMatrixFamily_1
open Matrix is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData
open SiegelGeometry (power_series_order_ideal GaloisLevelCompatibility exi_130)
open int_106 (Alg_100)
variable {h : ℕ}

def co : (power_series_order_ideal h → ℚ) ≃ₗ[ℚ] auxiliary_index_type (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem coordinate_eq_repr (y : power_series_order_ideal h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem integral_representation_iff_exists_int_coeff {y : power_series_order_ideal h → ℚ} : co y ∈ NondegenerateAdjointRepresentation (Fin h) ↔ ∃ m : power_series_order_ideal h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, coordinate_eq_repr, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem pairing_co_eq_neg_symplectic (x y : power_series_order_ideal h → ℚ) : auxiliary_polynomial_substitution_1 (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [auxiliary_polynomial_substitution_1, coordinate_eq_repr, J, dotProduct, mulVec, one_apply]
theorem complex_coordinates_eq_matrix_mul (W : SiegelGeometry.WittCoordinateLift h) (y : power_series_order_ideal h → ℚ) : eve_101 W (chain_of_injective_reindexing (co y)) = SiegelGeometry.derivation_to_triples W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [eve_101, chain_of_injective_reindexing, coordinate_eq_repr, SiegelGeometry.derivation_to_triples, ComplexArithmetic.K.complex_of_rooted_direction_system, mulVec, dotProduct, one_apply, add_comm]
theorem siegel_ex_eq_ex_double (z : ℂ) : SiegelGeometry.ex z = ComplexArithmetic.K.ex (2 * z) := by rw [SiegelGeometry.ex, ComplexArithmetic.K.ex]; congr 1; ring
theorem weight_vanishing_eq_norm_identity {W : SiegelGeometry.WittCoordinateLift h} (s : W.IsSymm) (y : power_series_order_ideal h → ℚ) : SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing W y = EvenAutomorphicFunctionConditions W (chain_of_injective_reindexing (co y)) := by
  rw [SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing, EvenAutomorphicFunctionConditions, exists_aeval_compatible_specialization, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : ComplexArithmetic.K.complex_of_rooted_direction_system (chain_of_injective_reindexing (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [ComplexArithmetic.K.complex_of_rooted_direction_system, chain_of_injective_reindexing, coordinate_eq_repr]
  have e₂ : ComplexArithmetic.K.complex_of_rooted_direction_system (chain_of_injective_reindexing (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [ComplexArithmetic.K.complex_of_rooted_direction_system, chain_of_injective_reindexing, coordinate_eq_repr]
  rw [eve_101, e₁, e₂, ComplexArithmetic.K.ex, ComplexArithmetic.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change SiegelGeometry.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [SiegelGeometry.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem complexify_eq_imaginary_smul {W : SiegelGeometry.WittCoordinateLift h} (s : W ∈ exi_130 h) :
    SiegelGeometry.derivation_to_triples W * (-SiegelGeometry.complex_of_rooted_direction_system W).map Complex.ofReal = Complex.I • SiegelGeometry.derivation_to_triples W := by
  obtain ⟨-, a, -, -, b⟩ := (SiegelGeometry.coefficient_norm_estimate h).1 W s
  have c : (SiegelGeometry.complex_of_rooted_direction_system W).map Complex.ofReal * fromRows W (1 : SiegelGeometry.WittCoordinateLift h) = _ := (b _).2 rfl
  have e : SiegelGeometry.derivation_to_triples W = (fromRows W (1 : SiegelGeometry.WittCoordinateLift h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [SiegelGeometry.derivation_to_triples, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-SiegelGeometry.complex_of_rooted_direction_system W).map Complex.ofReal = ((SiegelGeometry.complex_of_rooted_direction_system W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem cast_mul_vec_div_1 {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem symplectic_pairing_neg_double (x y : power_series_order_ideal h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← cast_mul_vec_div_1, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem symplectic_phase_eq {N : ℕ} (a : 0 < N) {k : ℤ} {u : SiegelGeometry.upper_half_plane_relation h ℤ} {i l : power_series_order_ideal h}
    (q : SiegelGeometry.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      SiegelGeometry.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := SiegelGeometry.number_field_prime_condition_16.exp_ad_and_neg_eq q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem mat_110 {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem scaled_rational_vector_mem {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : power_series_order_ideal h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ NondegenerateAdjointRepresentation (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, integral_representation_iff_exists_int_coeff]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem sum_abs_log_finite_places_le {e : Alg_100 →+* ℂ} {ε θ c} {W : SiegelGeometry.WittCoordinateLift h} (dyadic_quadratic_valuation_bound : PadicComplexRealization e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : Alg_100 → Alg_100}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h)) (act : ∀ N ≠ 0, DualLieFrames.ContinuousAutomorphismLift ε θ γ N (U N))
    (cyclotomic_exponents_compatible : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ NondegenerateAdjointRepresentation _ → U N a - U N' a ∈ NondegenerateAdjointRepresentation _) :
    ∃ u, GaloisLevelCompatibility σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : SiegelGeometry.upper_half_plane_relation h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : power_series_order_ideal h => integral_representation_iff_exists_int_coeff.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (integral_representation_iff_exists_int_coeff.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (exists_nonzero_quadratic_slice dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨dyadic_quadratic_valuation_bound.sg, dyadic_quadratic_valuation_bound.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := cyclotomic_exponents_compatible N N' a.ne' b _ (scaled_rational_vector_mem dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← cast_mul_vec_div_1, ← cast_mul_vec_div_1, integral_representation_iff_exists_int_coeff] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := SiegelGeometry.finite_place_chordal_distance_properties.ex_one_div_is_primitive_root (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (SiegelGeometry.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (SiegelGeometry.ex (1 / N)) = SiegelGeometry.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← SiegelGeometry.number_field_prime_condition_16.ex_zpow, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (scaled_rational_vector_mem dvd_rfl a.ne' (Pi.single i 1))).2 _
      (scaled_rational_vector_mem (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : power_series_order_ideal h → ℤ, e (ε (auxiliary_polynomial_substitution_1 (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        SiegelGeometry.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [dyadic_quadratic_valuation_bound.ex, siegel_ex_eq_ex_double, pairing_co_eq_neg_symplectic, symplectic_pairing_neg_double]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : power_series_order_ideal h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← cast_mul_vec_div_1, ← cast_mul_vec_div_1, s2, mulVec_smul, v, v, SiegelGeometry.number_field_prime_condition_16.ex_zpow, map_zpow₀, hk',
      ← SiegelGeometry.number_field_prime_condition_16.ex_zpow] at q
    exact symplectic_phase_eq a q
  · rw [weight_vanishing_eq_norm_identity dyadic_quadratic_valuation_bound.sg.1, weight_vanishing_eq_norm_identity dyadic_quadratic_valuation_bound.sg.1, cast_mul_vec_div_1, hu N' a.ne', dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, ← hσ,
      ((act N' a.ne').2 _ (scaled_rational_vector_mem (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end TorsionPoints_1.P.FiniteMatrixFamily_1
