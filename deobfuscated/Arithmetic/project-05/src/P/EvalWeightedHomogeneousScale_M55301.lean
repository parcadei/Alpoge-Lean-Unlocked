import P.BaseEstimateOfNormTransform_M98897

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (matrix_parameter_space (Fin g))}
    {F F' F'' G G' : period_coordinate_space (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ τ : Γ} {a a' t t' : matrix_parameter_space (Fin g)}

def period_law_and_lattice_invariance (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (matrix_parameter_space (Fin g))) (q : ℕ)
    (F : period_coordinate_space (Fin g) → ℂ) : Prop :=
  period_transformation_law Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    stable_of_integral_pairing q (geometric_differential (N • l)) F = F

theorem period_function_condition_1.period_lattice_of_function (h : period_function_condition_1 Ω L q F) : period_law_and_lattice_invariance Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem period_law_and_lattice_invariance.smul (h : period_law_and_lattice_invariance Ω L q F) (c : ℂ) : period_law_and_lattice_invariance Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem period_law_and_lattice_invariance.add (h : period_law_and_lattice_invariance Ω L q F) (h' : period_law_and_lattice_invariance Ω L q G) :
    period_law_and_lattice_invariance Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [stable_of_integral_pairing, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem period_law_and_lattice_invariance.eval_weighted_homogeneous_scale (h : period_law_and_lattice_invariance Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : period_law_and_lattice_invariance Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ differentiable_germ_smul h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, pairing_smul_equivariance, mul_smul, reindex_nsmul_1, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← reindex_nsmul_1, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (matrix_parameter_space (Fin g) ⧸ L)}

theorem galois_period_compatibility.both (c : galois_period_compatibility s u F F') (c' : galois_period_compatibility s u G G')
    (a : matrix_parameter_space (Fin g)) :
    ∃ n ≠ 0, ∀ a', TranslatedFrame u n a a' → s (F (geometric_differential a)) = F' (geometric_differential a') ∧
      s (G (geometric_differential a)) = G' (geometric_differential a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem galois_period_compatibility.add (c : galois_period_compatibility s u F F') (c' : galois_period_compatibility s u G G') :
    galois_period_compatibility s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem galois_period_compatibility.smul (c : galois_period_compatibility s u F F') (z : ℂ) :
    galois_period_compatibility s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem galois_period_compatibility.eval_weighted_homogeneous_scale (h : galois_period_compatibility s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    galois_period_compatibility s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [reindex_nsmul_1, reindex_smul_1, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.filtration_fiber_inv_pow_smul.local_data_add_nsmul c)

end

namespace ComplexTorusAction

theorem galois_period_compatibility_mul_1 (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1
    (X.action σ) G G') :
    galois_period_compatibility σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem stable_translate_lattice (hN : ∀ l ∈ X.lattice,
    stable_of_integral_pairing q (geometric_differential (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      stable_of_integral_pairing q (geometric_differential (t + (2 * n * N) • l)) F = stable_of_integral_pairing q
      (geometric_differential t) F ∧
      complex_phase ((q : ℝ) * real_pairing (geometric_differential t) (geometric_differential ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := exists_integer_substitution ht hl
  have e : real_pairing (geometric_differential t) (geometric_differential ((2 * n * N) • l)) = 2 * N * z := by
    rw [auxiliary_substitution_nsmul_left] at hz
    rw [pairing_geometric_differential, substitution_smul_right]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (complex_phase_eq_of_even_shift_1 (q * N * z) (by rw [e]; push_cast; ring)).trans complex_phase_zero⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), phase_translate_comp, smul_smul,
    mul_comm N, real_pairing_skew_2, e]
  rw [complex_phase_eq_of_even_shift_1 (t := 0) (-(q * N * z)) (by push_cast; ring), complex_phase_zero, one_smul, reindex_add]

theorem period_condition_reindex (h : period_law_and_lattice_invariance X.Ω X.lattice q F) (t : matrix_parameter_space (Fin g)) :
    period_law_and_lattice_invariance X.Ω X.lattice q (stable_of_integral_pairing q (geometric_differential t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_bounded_closure t
  refine ⟨h.1.stable_of_integral_pairing X.exi_130 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [phase_translate_comp, (ComplexTorusAction.stable_translate_lattice e ht hl).2, one_smul,
    add_comm, ← reindex_add, (ComplexTorusAction.stable_translate_lattice e ht hl).1]

private theorem map_reindexed_chain (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    stable_of_integral_pairing q (geometric_differential (N • l)) F' = F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n * N) a a') :
      σ.1 (F (geometric_differential a)) = F' (geometric_differential a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_finite_congruence_representatives_1 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.difference_mem_of_theta_approx (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [stable_of_integral_pairing, real_pairing, complex_phase_zero] using congrFun
    (ComplexTorusAction.stable_translate_lattice hN (h.nsmul_mem_of_mem_kernel n₁ ha) hl).1 0

theorem action_apply_reindexed (h' : period_function_condition_1 X.Ω X.lattice q F') (c : galois_period_compatibility σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : TranslatedFrame (X.action σ) (2 * n) a a') :
      σ.1 (F (geometric_differential a)) = F' (geometric_differential a') :=
  map_reindexed_chain one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem galois_compatibility_of_translated_frame (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    stable_of_integral_pairing q (geometric_differential (N • l)) F' = F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n * N) t t') :
      galois_period_compatibility σ.1 (X.action σ) (stable_of_integral_pairing q (geometric_differential t) F)
      (stable_of_integral_pairing q (geometric_differential t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.exists_smul_mem_bounded_closure a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_finite_congruence_representatives_1 (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.difference_mem_of_theta_approx (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := smul_mem_of_dvd_1 ha (dvd_mul_left m n)
  have ht' := smul_mem_of_dvd_1 ht (dvd_mul_right n m)
  have p := ex_auxiliary_substitution_congr (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).local_data_add_nsmul q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (ComplexTorusAction.stable_translate_lattice hN (h.nsmul_mem_of_mem_kernel n₁ ht) hl).1, ← e, stable_of_integral_pairing,
    stable_of_integral_pairing, map_mul, ← reindex_add, ← reindex_add,
    map_reindexed_chain N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [pairing_geometric_differential, auxiliary_substitution_nsmul_left, -nsmul_eq_mul] using Or.inl p

theorem galois_period_height_transfer (h' : period_function_condition_1 X.Ω X.lattice q F') (c : galois_period_compatibility σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : TranslatedFrame (X.action σ) (2 * n) t t') :
    galois_period_compatibility σ.1 (X.action σ) (stable_of_integral_pairing q (geometric_differential t) F)
      (stable_of_integral_pairing q (geometric_differential t') F') :=
  galois_compatibility_of_translated_frame one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem galois_period_unique (h' : period_law_and_lattice_invariance X.Ω X.lattice q F')
    (h'' : period_law_and_lattice_invariance X.Ω X.lattice q F'')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine eq_zero_of_vanishes_on_chain X.exi_130 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := exists_translated_frame_preserving_torsion (X := X) σ n₁ a'
  simp [← map_reindexed_chain N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← map_reindexed_chain M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem field_eq_of_generators (h' : period_function_condition_1 X.Ω X.lattice q F')
    (h'' : period_function_condition_1 X.Ω X.lattice q F'')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1 (X.action σ) F F'') :
      F' = F'' :=
  galois_period_unique h'.period_lattice_of_function h''.period_lattice_of_function c c'

theorem period_function_condition_transport (h : period_function_condition_1 X.Ω X.lattice q F)
    (h' : period_law_and_lattice_invariance X.Ω X.lattice q F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') : period_function_condition_1 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := exists_translated_frame_preserving_torsion (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := galois_compatibility_of_translated_frame N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact galois_period_unique (period_condition_reindex h' l') h' c' c

theorem galois_period_compatibility_one (h : period_function_condition_1 X.Ω X.lattice q F) :
    galois_period_compatibility (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := TranslatedFrame.difference_mem_of_theta_approx (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [stable_of_integral_pairing, real_pairing, complex_phase_zero] using congrFun
    (ComplexTorusAction.stable_translate_lattice (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem galois_period_compatibility_mul (h' : period_function_condition_1 X.Ω X.lattice q F')
    (h'' : period_function_condition_1 X.Ω X.lattice q F'')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility τ.1 (X.action τ) F' F'') :
    galois_period_compatibility (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := exists_finite_congruence_representatives_1 (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← action_apply_reindexed h'' c' n₀ (h.nsmul_mem_of_mem_kernel n₁ ha) (e.cancel_nonzero_differentiable_factor h), ← action_apply_reindexed h' c n₀ ha h]
  rfl

end ComplexTorusAction

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k q r : ℕ} {F : period_coordinate_space (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : ComplexTorusAction g k Γ} {σ : Γ}

namespace ComplexTorusAction

variable (X σ q) in
def period_function_space_1 : Submodule ℂ (period_coordinate_space (Fin g) → ℂ) where
  carrier := {F | ∃ F', period_law_and_lattice_invariance X.Ω X.lattice q F' ∧ galois_period_compatibility σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, period_function_condition_1.period_lattice_of_function (theta_function_space _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem differential_mem_period_function_space (h : F ∈ X.period_function_space_1 q σ) (t : matrix_parameter_space (Fin g)) :
    stable_of_integral_pairing q (geometric_differential t) F ∈ X.period_function_space_1 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_bounded_closure t
  obtain ⟨t', m⟩ := exists_finite_congruence_representatives_1 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, period_condition_reindex h t', galois_compatibility_of_translated_frame N₀ e c n₀ ht m⟩

private theorem rational_dilate_mem_period_space {s : ℕ} (h : F ∈ X.period_function_space_1 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.period_function_space_1 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.eval_weighted_homogeneous_scale r s₀ (by push_cast; field_simp), c.eval_weighted_homogeneous_scale r s₀⟩

theorem torsion_translate_mem_period_space (σ : Γ) (r : ℕ) (t : matrix_parameter_space (Fin g)) :
    exists_torsion_scalar_translate X.Ω r t ∈ X.period_function_space_1 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := rational_dilate_mem_period_space ⟨F', h'.period_lattice_of_function, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    exists_even_period_witnesses (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ differentiable_germ_smul h.1 _, fun l hl => by
      rw [e, pairing_smul_equivariance, ← reindex_nsmul_1, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : exists_torsion_scalar_translate X.Ω (2 * s) (matrix_parameter_of_residues b) ∈ X.period_function_space_1 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (ComplexTorusAction.differential_mem_period_function_space m _)
  have m₂ := ComplexTorusAction.differential_mem_period_function_space m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - matrix_parameter_of_residues b))
  rw [torsion_translate_scaling, Submodule.smul_mem_iff _ (complex_phase_ne_zero _), nsmul_inv_smul s₁,
    sub_add_cancel] at m₂
  convert rational_dilate_mem_period_space m₂ s₁ r using 2 with x
  rw [exists_torsion_scalar_translate, exists_torsion_scalar_translate, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem exists_galois_period_transform (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', period_function_condition_1 X.Ω X.lattice (r ^ 2) F' ∧ galois_period_compatibility σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := exists_even_period_witnesses r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.period_function_space_1 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (torsion_translate_mem_period_space σ r _)
  exact ⟨F', period_function_condition_transport h h' c, c⟩

variable (X) in
theorem exists_equivariant_period_action (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (theta_function_space X.Ω X.lattice (r ^ 2)),
      (∀ σ F, galois_period_compatibility σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : theta_function_space X.Ω X.lattice (r ^ 2)) : ∃ F' : theta_function_space X.Ω X.lattice (r ^ 2),
      galois_period_compatibility σ.1 (X.action σ) F.1 F'.1 :=
        (exists_galois_period_transform σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : theta_function_space X.Ω X.lattice (r ^ 2)) (c : galois_period_compatibility σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (field_eq_of_generators (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (galois_period_compatibility_one F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (galois_period_compatibility_mul (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem even_torsion_translate_relation (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, subgroup_level_condition X.lattice r t →
      galois_period_compatibility σ.1 (X.action σ) (exists_torsion_scalar_translate X.Ω r t) (d • exists_torsion_scalar_translate X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := exists_galois_period_transform σ r₀ hr
    (period_condition_torsion_translate (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [matrix_parameter_pairing]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := galois_period_height_transfer (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := exists_scalar_multiple_of_translate X.exi_130 r₀ h.1 fun a ha => by
    have c' := move a (smul_mem_of_dvd_1 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_lattice_range_iff.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, lattice_pair_index_1, dotProduct]
    rw [torsion_translate_pairing_formula X.exi_130 ha, show matrix_parameter_pairing 0 (r • a) = 0 by
      simp [matrix_parameter_pairing], mul_zero, add_zero, e, complex_phase_eq_neg_one_pow] at c'
    rw [e, complex_phase_eq_neg_one_pow]
    exact galois_period_unique (period_condition_reindex h.period_lattice_of_function a)
      (h.period_lattice_of_function.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => torsion_translate_ne_zero X.exi_130 r₀ 0 (eq_zero_of_vanishes_on_chain X.exi_130
    (period_condition_torsion_translate (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [matrix_parameter_pairing]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_finite_congruence_representatives_1 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ prime_matrix_lattice _ :=
      mem_of_integral_substitutions fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [auxiliary_substitution_skew_1, auxiliary_substitution_nsmul_left, Int.cast_neg, ← hz, substitution_smul_right, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, nsmul_inv_smul r₀, mul_smul]
      exact X.exponent _ mem)
    have e : stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential ((r : ℚ)⁻¹ • t))
      (exists_torsion_scalar_translate X.Ω r 0) = exists_torsion_scalar_translate X.Ω r t := by
      rw [torsion_translate_scaling, nsmul_inv_smul r₀, add_zero, show matrix_parameter_pairing 0 t = 0 by
        simp [matrix_parameter_pairing], Rat.cast_zero, complex_phase_zero,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end ComplexTorusAction

end NumberFieldEmbeddings_1

end
