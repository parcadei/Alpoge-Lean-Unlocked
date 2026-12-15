import P.EvalWeightedHomogeneousScale_M88781

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ}

namespace ComplexTorusAction

variable (X σ q) in
def period_function_space_1 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', period_law_and_lattice_invariance X.Ω X.lattice q F' ∧ galois_period_compatibility σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, period_function_condition_1.period_lattice_of_function (theta_function_space _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem reindex_mem_period_function_space (h : F ∈ X.period_function_space_1 q σ) (t : auxiliary_index_type (Fin g)) : trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F ∈ X.period_function_space_1 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_bounded_closure t
  obtain ⟨t', m⟩ := exists_finite_congruence_representatives_1 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, period_condition_reindex h t', galois_compatibility_of_translated_frame N₀ e c n₀ ht m⟩

theorem rational_dilate_mem_period_space {s : ℕ} (h : F ∈ X.period_function_space_1 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.period_function_space_1 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.eval_weighted_homogeneous_scale r s₀ (by push_cast; field_simp), c.eval_weighted_homogeneous_scale r s₀⟩

theorem torsion_translate_mem_period_space (σ : Γ) (r : ℕ) (t : auxiliary_index_type (Fin g)) : exists_torsion_scalar_translate X.Ω r t ∈ X.period_function_space_1 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := rational_dilate_mem_period_space ⟨F', h'.period_lattice_of_function, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := exists_even_period_witnesses (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ differentiable_germ_smul h.1 _, fun l hl => by rw [e, scaling_identity, ← reindex_nsmul_1, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : exists_torsion_scalar_translate X.Ω (2 * s) (exists_coordinate_slice_degree_lt_three b) ∈ X.period_function_space_1 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (reindex_mem_period_function_space m _)
  have m₂ := reindex_mem_period_function_space m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - exists_coordinate_slice_degree_lt_three b))
  rw [torsion_translate_smul_1, Submodule.smul_mem_iff _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), nsmul_inv_smul s₁, sub_add_cancel] at m₂
  convert rational_dilate_mem_period_space m₂ s₁ r using 2 with x
  rw [exists_torsion_scalar_translate, exists_torsion_scalar_translate, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem exists_galois_period_transform (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F) :
    ∃ F', period_function_condition_1 X.Ω X.lattice (r ^ 2) F' ∧ galois_period_compatibility σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := exists_even_period_witnesses r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.period_function_space_1 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (torsion_translate_mem_period_space σ r _)
  exact ⟨F', period_function_condition_transport h h' c, c⟩

variable (X) in
theorem exists_equivariant_period_action (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (theta_function_space X.Ω X.lattice (r ^ 2)),
      (∀ σ F, galois_period_compatibility σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : theta_function_space X.Ω X.lattice (r ^ 2)) : ∃ F' : theta_function_space X.Ω X.lattice (r ^ 2),
      galois_period_compatibility σ.1 (X.action σ) F.1 F'.1 := (exists_galois_period_transform σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : theta_function_space X.Ω X.lattice (r ^ 2)) (c : galois_period_compatibility σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (field_eq_of_generators (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (galois_period_compatibility_one F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (galois_period_compatibility_mul (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem even_torsion_translate_relation (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, subgroup_level_condition X.lattice r t →
      galois_period_compatibility σ.1 (X.action σ) (exists_torsion_scalar_translate X.Ω r t) (d • exists_torsion_scalar_translate X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := exists_galois_period_transform σ r₀ hr
    (period_condition_torsion_translate (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [auxiliary_polynomial_substitution_1]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := galois_period_height_transfer (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := exists_scalar_multiple_of_translate X.exi_130 r₀ h.1 fun a ha => by
    have c' := move a (smul_mem_of_dvd_1 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_lattice_range_iff.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, lattice_pair_index_1, dotProduct]
    rw [torsion_translate_smul X.exi_130 ha, show auxiliary_polynomial_substitution_1 0 (r • a) = 0 by simp [auxiliary_polynomial_substitution_1], mul_zero, add_zero, e, AdjointGeneratingTriple.quadratic_exp_invariant_int_shift] at c'
    rw [e, AdjointGeneratingTriple.quadratic_exp_invariant_int_shift]
    exact galois_period_unique (period_condition_reindex h.period_lattice_of_function a) (h.period_lattice_of_function.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => torsion_translate_ne_zero X.exi_130 r₀ 0 (eq_zero_of_vanishes_on_chain X.exi_130
    (period_condition_torsion_translate (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [auxiliary_polynomial_substitution_1]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_finite_congruence_representatives_1 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ NondegenerateAdjointRepresentation _ := mem_of_integral_substitutions fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [auxiliary_substitution_skew_1, auxiliary_substitution_nsmul_left, Int.cast_neg, ← hz, substitution_smul_right, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, nsmul_inv_smul r₀, mul_smul]
      exact X.exponent _ mem)
    have e : trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing ((r : ℚ)⁻¹ • t)) (exists_torsion_scalar_translate X.Ω r 0) = exists_torsion_scalar_translate X.Ω r t := by
      rw [torsion_translate_smul_1, nsmul_inv_smul r₀, add_zero, show auxiliary_polynomial_substitution_1 0 t = 0 by simp [auxiliary_polynomial_substitution_1], Rat.cast_zero, AdjointGeneratingTriple.ex_zero_2,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end ComplexTorusAction

end NumberFieldEmbeddings_1
