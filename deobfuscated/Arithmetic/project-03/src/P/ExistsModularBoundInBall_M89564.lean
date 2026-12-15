module
public import P.ProjectiveImageCriterion_M90199

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33

section number_field_integrality_condition_38
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev integral_model_ideal : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem exists_scalar_factor_of_mem_span {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem mem_integral_subset_iff {x : L} :
    x ∈ denominator_submodule O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ integral_model_ideal O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := exists_scalar_factor_of_mem_span O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem mul_mem_denominator_module {x y : L} (hy : y ∈ O) (hx : x ∈ denominator_submodule O D) : y * x ∈ denominator_submodule O D := by
  obtain ⟨hx, hI⟩ := (mem_integral_subset_iff O D).1 hx
  exact (mem_integral_subset_iff O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem add_mem_denominator_ideal {x y : L} (hx : x ∈ denominator_submodule O D) (hy : y ∈ denominator_submodule O D) :
    x + y ∈ denominator_submodule O D := by
  obtain ⟨hx, hxI⟩ := (mem_integral_subset_iff O D).1 hx
  obtain ⟨hy, hyI⟩ := (mem_integral_subset_iff O D).1 hy
  exact (mem_integral_subset_iff O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem denominator_mem_denominator_ideal : algebraMap (MvPolynomial τ ℚ) L D ∈ denominator_submodule O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def polynomial_subalgebra : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := root_relation_subgroup (denominator_submodule O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact add_mem_denominator_ideal O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using mul_mem_denominator_module O D O.zero_mem hx
  algebraMap_mem' a x hx := mul_mem_denominator_module O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem coe_multiplier_ring : (polynomial_subalgebra O D : Set L) = root_relation_subgroup (denominator_submodule O D) := rfl

omit [Fintype τ] in
theorem order_le_multiplier_ring : O ≤ polynomial_subalgebra O D := fun _ hy _ hx => mul_mem_denominator_module O D hy hx

theorem multiplier_ring_finitely_generated (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (polynomial_subalgebra O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (denominator_mem_denominator_ideal O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem exists_modular_bound_in_ball (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    integral_model_ideal O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem multiplier_ring_integrality (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : polynomial_submodule_integrality_condition O.toSubmodule) : polynomial_submodule_integrality_condition (polynomial_subalgebra O D).toSubmodule := by
  obtain ⟨N, hN⟩ := exists_modular_bound_in_ball O D hfg
  have ten_101 : ∀ x ∈ denominator_submodule O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (mem_integral_subset_iff O D).1 hx
    exact exists_scalar_factor_of_mem_span O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have h_mem_1253 : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, hle_103⟩ := ten_101 _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at hle_103
    rw [Algebra.smul_def, mul_left_comm, hle_103, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨h_mem_1253, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem integral_mem_of_multiplier_ring_le (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : polynomial_subalgebra O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := exists_modular_bound_in_ball O D hfg
  have h_loc_2702 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ integral_model_ideal O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ integral_model_ideal O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨h_mem_1935, h_le_1637⟩ := (mem_integral_subset_iff O D).1 hj
    have h_loc_23498 : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, h_mem_1935⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx h_le_1637)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨h_loc_23498, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (h_loc_2702 _ x.2)).pow _).mul ((h_loc_2702 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ integral_model_ideal O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := exists_scalar_factor_of_mem_span O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (h_loc_2702 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ integral_model_ideal O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end number_field_integrality_condition_38

theorem integral_polynomial_statement_holds : exists_finite_overalgebra_with_integrality_test := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨polynomial_subalgebra O D, coe_multiplier_ring O D, order_le_multiplier_ring O D, multiplier_ring_finitely_generated O D hfg hD',
    multiplier_ring_integrality O D hfg hD', fun hle => integral_mem_of_multiplier_ring_le O D hfg hint hle⟩

end w_arith.number_field_absolute_value_condition_33
