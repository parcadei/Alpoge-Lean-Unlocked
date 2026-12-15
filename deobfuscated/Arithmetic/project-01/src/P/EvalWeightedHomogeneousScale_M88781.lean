import P.BaseEstimateOfNormTransform_M12919

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ τ : Γ} {a a' t t' : auxiliary_index_type (Fin g)}

def period_law_and_lattice_invariance (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxiliary_index_type (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  DifferentiablePointGerm Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing (N • l)) F = F

theorem period_function_condition_1.period_lattice_of_function (h : period_function_condition_1 Ω L q F) : period_law_and_lattice_invariance Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem period_law_and_lattice_invariance.smul (h : period_law_and_lattice_invariance Ω L q F) (c : ℂ) : period_law_and_lattice_invariance Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem period_law_and_lattice_invariance.add (h : period_law_and_lattice_invariance Ω L q F) (h' : period_law_and_lattice_invariance Ω L q G) : period_law_and_lattice_invariance Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [trdeg_of_independent_coordinate_polynomials, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem period_law_and_lattice_invariance.eval_weighted_homogeneous_scale (h : period_law_and_lattice_invariance Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : period_law_and_lattice_invariance Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ differentiable_germ_smul h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, scaling_identity, mul_smul, reindex_nsmul_1, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← reindex_nsmul_1, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)}

theorem galois_period_compatibility.both (c : galois_period_compatibility s u F F') (c' : galois_period_compatibility s u G G') (a : auxiliary_index_type (Fin g)) :
    ∃ n ≠ 0, ∀ a', TranslatedFrame u n a a' → s (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a') ∧ s (G (chain_of_injective_reindexing a)) = G' (chain_of_injective_reindexing a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem galois_period_compatibility.add (c : galois_period_compatibility s u F F') (c' : galois_period_compatibility s u G G') :
    galois_period_compatibility s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem galois_period_compatibility.smul (c : galois_period_compatibility s u F F') (z : ℂ) : galois_period_compatibility s u (z • F) (s z • F') :=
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

theorem galois_period_compatibility_mul_1 (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1 (X.action σ) G G') :
    galois_period_compatibility σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem lattice_shift_symmetry (hN : ∀ l ∈ X.lattice, trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing (t + (2 * n * N) • l)) F = trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F ∧
      ex ((q : ℝ) * sym (chain_of_injective_reindexing t) (chain_of_injective_reindexing ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := exists_integer_substitution ht hl
  have e : sym (chain_of_injective_reindexing t) (chain_of_injective_reindexing ((2 * n * N) • l)) = 2 * N * z := by
    rw [auxiliary_substitution_nsmul_left] at hz
    rw [sym_reindex_eq_substitution, substitution_smul_right]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (AdjointGeneratingTriple.ex_eq_of_sub_even (q * N * z) (by rw [e]; push_cast; ring)).trans AdjointGeneratingTriple.ex_zero_2⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), period_uniformization_comp, smul_smul, mul_comm N, AdjointGeneratingTriple.sym_skew, e]
  rw [AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (-(q * N * z)) (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2, one_smul, reindex_add]

theorem period_condition_reindex (h : period_law_and_lattice_invariance X.Ω X.lattice q F) (t : auxiliary_index_type (Fin g)) :
    period_law_and_lattice_invariance X.Ω X.lattice q (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_bounded_closure t
  refine ⟨h.1.trdeg_of_independent_coordinate_polynomials X.exi_130 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [period_uniformization_comp, (lattice_shift_symmetry e ht hl).2, one_smul, add_comm, ← reindex_add, (lattice_shift_symmetry e ht hl).1]

theorem map_reindexed_chain (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing (N • l)) F' = F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n * N) a a') : σ.1 (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_finite_congruence_representatives_1 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.difference_mem_of_theta_approx (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [trdeg_of_independent_coordinate_polynomials, sym, AdjointGeneratingTriple.ex_zero_2] using congrFun (lattice_shift_symmetry hN (h.nsmul_mem_of_mem_kernel n₁ ha) hl).1 0

theorem action_apply_reindexed (h' : period_function_condition_1 X.Ω X.lattice q F') (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : TranslatedFrame (X.action σ) (2 * n) a a') : σ.1 (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a') :=
  map_reindexed_chain one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem galois_compatibility_of_translated_frame (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing (N • l)) F' = F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n * N) t t') : galois_period_compatibility σ.1 (X.action σ) (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F) (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t') F') := by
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
  rw [← (lattice_shift_symmetry hN (h.nsmul_mem_of_mem_kernel n₁ ht) hl).1, ← e, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, map_mul, ← reindex_add, ← reindex_add,
    map_reindexed_chain N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [sym_reindex_eq_substitution, auxiliary_substitution_nsmul_left, -nsmul_eq_mul] using Or.inl p

theorem galois_period_height_transfer (h' : period_function_condition_1 X.Ω X.lattice q F') (c : galois_period_compatibility σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : TranslatedFrame (X.action σ) (2 * n) t t') :
    galois_period_compatibility σ.1 (X.action σ) (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F) (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t') F') :=
  galois_compatibility_of_translated_frame one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem galois_period_unique (h' : period_law_and_lattice_invariance X.Ω X.lattice q F') (h'' : period_law_and_lattice_invariance X.Ω X.lattice q F'')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine eq_zero_of_vanishes_on_chain X.exi_130 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := exists_translated_frame_preserving_torsion (X := X) σ n₁ a'
  simp [← map_reindexed_chain N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← map_reindexed_chain M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem field_eq_of_generators (h' : period_function_condition_1 X.Ω X.lattice q F') (h'' : period_function_condition_1 X.Ω X.lattice q F'')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (c' : galois_period_compatibility σ.1 (X.action σ) F F'') : F' = F'' :=
  galois_period_unique h'.period_lattice_of_function h''.period_lattice_of_function c c'

theorem period_function_condition_transport (h : period_function_condition_1 X.Ω X.lattice q F) (h' : period_law_and_lattice_invariance X.Ω X.lattice q F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') : period_function_condition_1 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := exists_translated_frame_preserving_torsion (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := galois_compatibility_of_translated_frame N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact galois_period_unique (period_condition_reindex h' l') h' c' c

theorem galois_period_compatibility_one (h : period_function_condition_1 X.Ω X.lattice q F) : galois_period_compatibility (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := TranslatedFrame.difference_mem_of_theta_approx (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [trdeg_of_independent_coordinate_polynomials, sym, AdjointGeneratingTriple.ex_zero_2] using congrFun (lattice_shift_symmetry (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem galois_period_compatibility_mul (h' : period_function_condition_1 X.Ω X.lattice q F') (h'' : period_function_condition_1 X.Ω X.lattice q F'')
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
