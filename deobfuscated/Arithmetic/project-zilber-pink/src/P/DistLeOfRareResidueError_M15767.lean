import P.RiemannThetaAddition_M01083
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.CompatibleRealComplexCoordinates
variable {g r : ℕ}

def homogeneous_frobenius_lift (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (power_series_order_ideal g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem homogeneous_lift_inl (z : Fin g → ℂ) : homogeneous_frobenius_lift g z ∘ .inl = z := rfl
theorem homogeneous_lift_inr (z : Fin g → ℂ) : homogeneous_frobenius_lift g z ∘ .inr = 0 := rfl
def EvenAutomorphicFunctionConditions (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℂ) (z : Fin g → ℂ) : ℂ := period_point_functional τ (x + homogeneous_frobenius_lift g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem automorphic_factor_exp (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℂ) (z : Fin g → ℂ) : EvenAutomorphicFunctionConditions τ x z = ∑' n, ex ((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - x ∘ .inr) ⬝ᵥ τ *ᵥ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - x ∘ .inr) / 2 +
    (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [EvenAutomorphicFunctionConditions, period_point_functional, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + homogeneous_frobenius_lift g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + homogeneous_frobenius_lift g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← determinant_product_equations_add, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem automorphic_factor_zero (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℂ) : EvenAutomorphicFunctionConditions τ x 0 = period_point_functional τ x := by simp [EvenAutomorphicFunctionConditions, ex_zero_2]
theorem automorphic_norm_neg (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℂ) (z : Fin g → ℂ) : EvenAutomorphicFunctionConditions τ (-x) (-z) = EvenAutomorphicFunctionConditions τ x z := by
  rw [EvenAutomorphicFunctionConditions, EvenAutomorphicFunctionConditions, map_neg, ← neg_add, complex_transform_neg, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem automorphic_factor_translate (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℂ) (z : Fin g → ℂ) (n : IntegralLieBracketBasis g) :
    EvenAutomorphicFunctionConditions τ (x + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) z = ex (exists_combined_theta_data n / 2 + exists_integral_adjoint_separator (J (Fin g) ℤ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) x / 2) * EvenAutomorphicFunctionConditions τ x z := by
  rw [EvenAutomorphicFunctionConditions, EvenAutomorphicFunctionConditions, add_right_comm, complex_function_transform_add_shift, show number_field_prime_condition_16.exists_bounded_eliminant_of_invariant_family n = ex (exists_combined_theta_data n / 2) by rw [number_field_prime_condition_16.exists_bounded_eliminant_of_invariant_family, cast_dot_product]; rfl, mul_right_comm,
    mul_comm (period_point_functional _ _), ← mul_assoc, separator_add_right, symplectic_pairing_eq_dot_difference _ (homogeneous_frobenius_lift g z), homogeneous_lift_inl, homogeneous_lift_inr, show (x + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) ∘ Sum.inr = x ∘ .inr + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ∘ .inr from rfl]
  simp only [← determinant_product_equations_add, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem automorphic_factor_product {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {a b c d y : power_series_order_ideal g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (EvenAutomorphicFunctionConditions τ a p * EvenAutomorphicFunctionConditions τ b q * EvenAutomorphicFunctionConditions τ c s * EvenAutomorphicFunctionConditions τ d t) =
      ∑ m : power_series_order_ideal g → Fin 2, ex (exists_integral_adjoint_separator (J (Fin g) ℤ) y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) / 2) *
        (EvenAutomorphicFunctionConditions τ (a + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (p + w) * EvenAutomorphicFunctionConditions τ (b + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (q + w) *
          EvenAutomorphicFunctionConditions τ (c + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (s + w) * EvenAutomorphicFunctionConditions τ (d + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (t + w)) := by
  have R := riemann_theta_addition h (a := a + homogeneous_frobenius_lift g p) (b := b + homogeneous_frobenius_lift g q) (c := c + homogeneous_frobenius_lift g s) (d := d + homogeneous_frobenius_lift g t) (y := y + homogeneous_frobenius_lift g w) (by
    have := congrArg (homogeneous_frobenius_lift g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [EvenAutomorphicFunctionConditions]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + homogeneous_frobenius_lift g (z + w) = x + homogeneous_frobenius_lift g z + (y + homogeneous_frobenius_lift g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have deformed_anticommutator : ∀ x : power_series_order_ideal g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := sum_dot_product_translate e2 e'
  have mul_pow_add_sq_le := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (period_point_functional _ _), mul_mul_mul_comm (_ * period_point_functional _ _), mul_mul_mul_comm (_ * period_point_functional _ _), mul_right_comm,
    ← mul_assoc (ex (exists_integral_adjoint_separator _ y _ / 2)), mul_right_comm (ex (exists_integral_adjoint_separator _ y _ / 2))]
  simp only [← determinant_product_equations_add, deformed_anticommutator, quadratic_pairing_add_left, symplectic_pairing_eq_dot_difference (homogeneous_frobenius_lift g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), homogeneous_lift_inl, homogeneous_lift_inr,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at mul_pow_add_sq_le ⊢
  congr 2
  linear_combination r1 / 2 + mul_pow_add_sq_le / 4
theorem scaled_derivative_ne_zero {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℂ) (z : Fin g → ℂ) : ∃ m, EvenAutomorphicFunctionConditions τ (x + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, period_point_functional τ (x + homogeneous_frobenius_lift g z + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (ex_pow_succ_ne_zero _)
  generalize x + homogeneous_frobenius_lift g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (complex_transform_ne_zero hτ)
  replace hp : period_point_functional τ p ≠ 0 := hp
  have ana_103 := fun p => ((complex_function_condition_of_mem hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (ana_103 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (ana_103 p) (fun t _ => by
    have := riemann_theta_addition hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, complex_transform_neg, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem differentiable_automorphic_norm_along_line {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => EvenAutomorphicFunctionConditions τ x (z + s • v) := by
  simp only [EvenAutomorphicFunctionConditions, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((complex_function_condition_of_mem h).2 _ _).mul (by fun_prop)

theorem ex_pow (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← ex_zpow, Int.cast_natCast]
theorem coordinate_derivative_of_simple_root {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (ex_pow _ _).trans (ex_eq_of_sub_even s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def relation_idempotent_presentation {M : ℕ} (c : FiniteRelationWitnesses g M) : IntegralLieBracketBasis g := fun i => ((c i : ℕ) : ℤ)
def combined_coordinate_index (M : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : (Fin g → ℂ) → ℂ := EvenAutomorphicFunctionConditions τ ((M : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
theorem combined_coordinate_neg_neg (M : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) (z : Fin g → ℂ) : combined_coordinate_index M τ (-a) (-z) = combined_coordinate_index M τ a z := by
  rw [combined_coordinate_index, combined_coordinate_index, map_neg, smul_neg, automorphic_norm_neg]
theorem evaluation_at_zero {M : ℕ} (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : combined_coordinate_index M τ (relation_idempotent_presentation c) 0 = number_field_evaluation_estimate M τ c :=
  (automorphic_factor_zero _ _).trans ((transform_div_nat τ (relation_idempotent_presentation c) M).symm.trans (by simp [number_field_evaluation_estimate, relation_idempotent_presentation]))
theorem dist_le_of_rare_residue_error {M : ℕ} (h : 0 < M) (a : IntegralLieBracketBasis g) : ∃ (c : FiniteRelationWitnesses g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - relation_idempotent_presentation c i) ∧
    ∀ τ z, combined_coordinate_index M τ a z = ex (k / (2 * M)) * combined_coordinate_index M τ (relation_idempotent_presentation c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : FiniteRelationWitnesses g M) (n : IntegralLieBracketBasis g), a = relation_idempotent_presentation c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * exists_combined_theta_data n + map_aeval_eq_zero_of_ker_le n (relation_idempotent_presentation c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [combined_coordinate_index, combined_coordinate_index, map_add, complex_map_nsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ this, automorphic_factor_translate, separator_smul_right, adjoint_separator_eq_linearized_chart]
  congr 2; push_cast; field_simp
theorem mat_110 {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, complex_map_nsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem exists_multiple_of_eigenvalue_mem {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (a : IntegralLieBracketBasis g) :
    ∃ p : FiniteRelationWitnesses g M, number_field_evaluation_estimate M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + relation_idempotent_presentation p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := scaled_derivative_ne_zero hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) 0
  rw [← mat_110 (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := dist_le_of_rare_residue_error h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, evaluation_at_zero τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + relation_idempotent_presentation p i, by linear_combination ht⟩
theorem exists_uniform_relation_witnesses {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : IntegralLieBracketBasis g} (e : a + b + c + d = s + s) :
    ∃ (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : (power_series_order_ideal g → Fin 2) → Fin 4 → FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (combined_coordinate_index M τ a x * combined_coordinate_index M τ b y * combined_coordinate_index M τ c z * combined_coordinate_index M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (combined_coordinate_index M τ (relation_idempotent_presentation (p η 0)) (-(z + w)) * combined_coordinate_index M τ (relation_idempotent_presentation (p η 1)) (-(u + w)) * combined_coordinate_index M τ (relation_idempotent_presentation (p η 2)) (x + w) *
          combined_coordinate_index M τ (relation_idempotent_presentation (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using dist_le_of_rare_residue_error (g := g) h
  choose N hN using coordinate_derivative_of_simple_root h
  let f : IntegralLieBracketBasis g → (power_series_order_ideal g → Fin 2) → IntegralLieBracketBasis g := fun a η => a + -s + (q : ℤ) • weighted_product_bound η
  refine ⟨fun η => N (map_aeval_eq_zero_of_ker_le (-s) (weighted_product_bound η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (automorphic_factor_product hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← mat_110 (show 0 < q by omega)]
  change _ * (combined_coordinate_index _ τ (f a η) _ * combined_coordinate_index _ τ (f b η) _ * combined_coordinate_index _ τ (f c η) _ * combined_coordinate_index _ τ (f d η) _) = _ * (combined_coordinate_index _ τ (relation_idempotent_presentation (C (-f c η))) _ *
    combined_coordinate_index _ τ (relation_idempotent_presentation (C (-f d η))) _ * combined_coordinate_index _ τ (relation_idempotent_presentation (C (f a η))) _ * combined_coordinate_index _ τ (relation_idempotent_presentation (C (-f b η))) _)
  rw [← combined_coordinate_neg_neg _ _ (f b η), ← combined_coordinate_neg_neg _ _ (f c η), ← combined_coordinate_neg_neg _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    separator_smul_left, adjoint_separator_eq_linearized_chart]
  simp only [Int.cast_add, add_div, determinant_product_equations_add]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev coordinate_components_invariant_1 {R : Type} (Y : power_series_order_ideal (g + r) → R) : power_series_order_ideal g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev loc_100 {R : Type} (Y : power_series_order_ideal (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev exists_bounded_conjugate_cocharacter {R : Type} (Y : power_series_order_ideal (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem dot_product_fin_add (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem coordinate_pairing_formula (X Y : power_series_order_ideal (g + r) → ℂ) :
    exists_integral_adjoint_separator (J _ ℤ) X Y = exists_integral_adjoint_separator (J _ ℤ) (coordinate_components_invariant_1 X) (coordinate_components_invariant_1 Y) + (exists_bounded_conjugate_cocharacter X ⬝ᵥ loc_100 Y - loc_100 X ⬝ᵥ exists_bounded_conjugate_cocharacter Y) := by
  rw [symplectic_pairing_eq_dot_difference, symplectic_pairing_eq_dot_difference, dot_product_fin_add, dot_product_fin_add]
  change -(coordinate_components_invariant_1 X ∘ .inl ⬝ᵥ coordinate_components_invariant_1 Y ∘ .inr + _) + (coordinate_components_invariant_1 X ∘ .inr ⬝ᵥ coordinate_components_invariant_1 Y ∘ .inl + _) = _
  ring
def period_series_value (T : WittCoordinateLift (g + r)) (Y : power_series_order_ideal (g + r) → ℂ) : ℂ :=
  EvenAutomorphicFunctionConditions (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (coordinate_components_invariant_1 Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ exists_bounded_conjugate_cocharacter Y)) *
    ex (exists_bounded_conjugate_cocharacter Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ exists_bounded_conjugate_cocharacter Y - loc_100 Y) / 2)
theorem period_series_expansion {T : WittCoordinateLift (g + r)} (h : T.IsSymm) (Y : power_series_order_ideal (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - coordinate_components_invariant_1 Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -exists_bounded_conjugate_cocharacter Y) :
    period_series_value T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [period_series_value, automorphic_factor_exp, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => dot_product_fin_add _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← determinant_product_equations_add, dot_product_fin_add (U n), dot_product_fin_add (U n), dot_product_fin_add (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ coordinate_components_invariant_1 Y ∘ .inl + _) + (coordinate_components_invariant_1 Y ∘ .inr ⬝ᵥ coordinate_components_invariant_1 Y ∘ .inl + _) / 2)
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - coordinate_components_invariant_1 Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem period_series_neg (T : WittCoordinateLift (g + r)) (Y : power_series_order_ideal (g + r) → ℂ) : period_series_value T (-Y) = period_series_value T Y := by
  rw [period_series_value, period_series_value, show coordinate_components_invariant_1 (-Y) = -coordinate_components_invariant_1 Y from rfl, show exists_bounded_conjugate_cocharacter (-Y) = -exists_bounded_conjugate_cocharacter Y from rfl, show loc_100 (-Y) = -loc_100 Y from rfl, mulVec_neg,
    mulVec_neg, automorphic_norm_neg, ← neg_sub', neg_dotProduct_neg]
theorem series_value_eq_restricted_transform (T : WittCoordinateLift (g + r)) {Y : power_series_order_ideal (g + r) → ℂ} (h : exists_bounded_conjugate_cocharacter Y = 0) :
    period_series_value T Y = period_point_functional (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (coordinate_components_invariant_1 Y) := by
  simp [period_series_value, h, automorphic_factor_zero, ex_zero_2]
theorem period_series_transform (T : WittCoordinateLift (g + r)) (Y : power_series_order_ideal (g + r) → ℂ) {D : power_series_order_ideal (g + r) → ℂ} {n : IntegralLieBracketBasis g} (h1 : coordinate_components_invariant_1 D = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) (h2 : exists_bounded_conjugate_cocharacter D = 0) :
    period_series_value T (Y + D) = ex (exists_combined_theta_data n / 2 + exists_integral_adjoint_separator (J _ ℤ) D Y / 2) * period_series_value T Y := by
  rw [period_series_value, period_series_value, show coordinate_components_invariant_1 (Y + D) = coordinate_components_invariant_1 Y + coordinate_components_invariant_1 D from rfl, show exists_bounded_conjugate_cocharacter (Y + D) = exists_bounded_conjugate_cocharacter Y + exists_bounded_conjugate_cocharacter D from rfl,
    show loc_100 (Y + D) = loc_100 Y + loc_100 D from rfl, coordinate_pairing_formula, h1, h2, add_zero, automorphic_factor_translate, mul_right_comm, mul_comm (EvenAutomorphicFunctionConditions _ _ _), ← mul_assoc]
  simp only [← determinant_product_equations_add, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (loc_100 D)]
  congr 2; ring
section
variable {T : WittCoordinateLift (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ exi_130 g) {H : IntegralLieBracketBasis g → power_series_order_ideal (g + r) → ℂ}
  (h1 : ∀ m, coordinate_components_invariant_1 (H m) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (h2 : ∀ m, exists_bounded_conjugate_cocharacter (H m) = 0) (h3 : ∀ m, loc_100 (H m) = 0)
include h1 h2 h3
theorem block_translation_formula (Y : power_series_order_ideal (g + r) → ℂ) (m : IntegralLieBracketBasis g) : period_series_value T (Y + (2 : ℂ)⁻¹ • H m) =
    EvenAutomorphicFunctionConditions (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (coordinate_components_invariant_1 Y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ exists_bounded_conjugate_cocharacter Y)) *
    ex (exists_bounded_conjugate_cocharacter Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ exists_bounded_conjugate_cocharacter Y - loc_100 Y) / 2) := by
  rw [period_series_value, show coordinate_components_invariant_1 (Y + (2 : ℂ)⁻¹ • H m) = coordinate_components_invariant_1 Y + (2 : ℂ)⁻¹ • coordinate_components_invariant_1 (H m) from rfl,
    show exists_bounded_conjugate_cocharacter (Y + (2 : ℂ)⁻¹ • H m) = exists_bounded_conjugate_cocharacter Y + (2 : ℂ)⁻¹ • exists_bounded_conjugate_cocharacter (H m) from rfl,
    show loc_100 (Y + (2 : ℂ)⁻¹ • H m) = loc_100 Y + (2 : ℂ)⁻¹ • loc_100 (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem exists_nonzero_half_period_translate (Y : power_series_order_ideal (g + r) → ℂ) : ∃ m, period_series_value T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (scaled_derivative_ne_zero h _ _).imp fun m a => (block_translation_formula h1 h2 h3 Y m).trans_ne (mul_ne_zero a (ex_pow_succ_ne_zero _))
theorem period_series_translation {a b c d y : power_series_order_ideal (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (period_series_value T a * period_series_value T b * period_series_value T c * period_series_value T d) = ∑ m : power_series_order_ideal g → Fin 2, ex (exists_integral_adjoint_separator (J _ ℤ) y (H (weighted_product_bound m)) / 2) *
      (period_series_value T (a + y + (2 : ℂ)⁻¹ • H (weighted_product_bound m)) * period_series_value T (b + y + (2 : ℂ)⁻¹ • H (weighted_product_bound m)) * period_series_value T (c + y + (2 : ℂ)⁻¹ • H (weighted_product_bound m)) *
        period_series_value T (d + y + (2 : ℂ)⁻¹ • H (weighted_product_bound m))) := by
  have e1 : coordinate_components_invariant_1 a + coordinate_components_invariant_1 b + coordinate_components_invariant_1 c + coordinate_components_invariant_1 d + coordinate_components_invariant_1 y + coordinate_components_invariant_1 y = 0 := congrArg coordinate_components_invariant_1 e
  have e2 : exists_bounded_conjugate_cocharacter a + exists_bounded_conjugate_cocharacter b + exists_bounded_conjugate_cocharacter c + exists_bounded_conjugate_cocharacter d + exists_bounded_conjugate_cocharacter y + exists_bounded_conjugate_cocharacter y = 0 := congrArg exists_bounded_conjugate_cocharacter e
  have spe_100 : loc_100 a + loc_100 b + loc_100 c + loc_100 d + loc_100 y + loc_100 y = 0 := congrArg loc_100 e
  have x1 : ∀ x, coordinate_components_invariant_1 (x + y) = coordinate_components_invariant_1 x + coordinate_components_invariant_1 y := fun _ => rfl
  have deformed_anticommutator : ∀ x, exists_bounded_conjugate_cocharacter (x + y) = exists_bounded_conjugate_cocharacter x + exists_bounded_conjugate_cocharacter y := fun _ => rfl
  have cubic_parameter_bound : ∀ x, loc_100 (x + y) = loc_100 x + loc_100 y := fun _ => rfl
  simp only [block_translation_formula h1 h2 h3, coordinate_pairing_formula, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, deformed_anticommutator, cubic_parameter_bound, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [period_series_value]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := automorphic_factor_product h e1 (p := -(Z *ᵥ exists_bounded_conjugate_cocharacter a)) (q := -(Z *ᵥ exists_bounded_conjugate_cocharacter b)) (s := -(Z *ᵥ exists_bounded_conjugate_cocharacter c)) (t := -(Z *ᵥ exists_bounded_conjugate_cocharacter d)) (w := -(Z *ᵥ exists_bounded_conjugate_cocharacter y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (sum_dot_product_translate e2 (a' := W *ᵥ exists_bounded_conjugate_cocharacter a - loc_100 a) (b' := W *ᵥ exists_bounded_conjugate_cocharacter b - loc_100 b) (c' := W *ᵥ exists_bounded_conjugate_cocharacter c - loc_100 c)
    (d' := W *ᵥ exists_bounded_conjugate_cocharacter d - loc_100 d) (p' := W *ᵥ exists_bounded_conjugate_cocharacter y - loc_100 y) (by linear_combination w - spe_100))
  simp only [add_div, determinant_product_equations_add] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end is_admissible_matrix.CompatibleRealComplexCoordinates
