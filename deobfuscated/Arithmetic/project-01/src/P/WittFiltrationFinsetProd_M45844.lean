import P.CountingScaleBounds_M41203
import P.ExistsBoundedCounterexampleCondition_M25243

namespace ArithmeticAnalysis

section
variable {α β : Type} {k n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ}

theorem WeightedCoordinateMonomial.pow (h : WeightedCoordinateMonomial k n F) (e : ℕ) : WeightedCoordinateMonomial k (n * e) fun x z => F x z ^ e := by
  induction e with
  | zero => simpa using WeightedCoordinateMonomial.one
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem WeightedCoordinateMonomial.coordinate_pow (a : α) (e : ℕ) : WeightedCoordinateMonomial k e fun x (_ : β → ℂ) => x a ^ e := by
  simpa only [one_mul] using (WeightedCoordinateMonomial.left (k := k) (β := β) a).pow e

theorem WeightedCoordinateMonomial.witt_filtration_finset_prod {γ : Type} [Fintype γ] (χ : γ → α) :
    WeightedCoordinateMonomial k (Fintype.card γ) fun x (_ : β → ℂ) => ∏ c, x (χ c) := by
  classical
  have key (s : Finset γ) : WeightedCoordinateMonomial k s.card fun x (_ : β → ℂ) => ∏ c ∈ s, x (χ c) := by
    induction s using Finset.induction_on with
    | empty => simpa using WeightedCoordinateMonomial.one
    | insert c s hc ih =>
      simpa only [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, add_comm] using (WeightedCoordinateMonomial.left (χ c)).mul ih
  exact key Finset.univ

theorem WeightedCoordinateMonomial.smul (h : WeightedCoordinateMonomial k n F) (c : ℂ) (x : α → ℂ) (z : β → ℂ) :
    F (c • x) (c ^ k • z) = c ^ n * F x z := by
  induction h with
  | one => simp
  | left a => simp
  | right b => simp
  | mul _ _ hF hG =>
    simp only [hF, hG]
    ring

theorem WeightedCoordinateMonomial.exists_uniform_local_factor_bound (h : WeightedCoordinateMonomial k n F) (C : ℝ) :
    ∃ D : ℝ, ∀ x z, (∀ a, ‖x a‖ ≤ C) → (∀ b, ‖z b‖ ≤ C) → ‖F x z‖ ≤ D := by
  induction h with
  | one => exact ⟨1, fun _ _ _ _ => norm_one.le⟩
  | left a => exact ⟨C, fun _ _ hx _ => hx a⟩
  | right b => exact ⟨C, fun _ _ _ hz => hz b⟩
  | mul _ _ hF hG =>
    obtain ⟨D, hD⟩ := hF
    obtain ⟨E, hE⟩ := hG
    exact ⟨D * E, fun x z hx hz => norm_mul_le_of_le (hD x z hx hz) (hE x z hx hz)⟩

end

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : ReducedFormFamily σ α β S k)

omit [Fintype S] in
theorem ReducedFormFamily.exists_bound_on_forms {n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ} (h : WeightedCoordinateMonomial k n F) (s : S) :
    ∃ B, has_bounded_polynomial_representation_1 X.domain B fun ξ => F (X.null s ξ) (X.form s ξ) := by
  induction h with
  | one => exact ⟨0, has_bounded_polynomial_representation_1.const IsOfFinOrder.one⟩
  | left a => exact X.null_phase_condition s a
  | right b => exact X.exists_bound_scaled_gram_form s b
  | mul _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨_, hA.mul hB⟩

theorem ReducedFormFamily.exists_larger_reduced_system {ι : Type} [Fintype ι] {n : ℕ} {F : ι → (α → ℂ) → (β → ℂ) → ℂ}
    (hF : ∀ i, WeightedCoordinateMonomial k n (F i)) (pure : ∀ a, ∃ i, ∀ x z, F i x z = x a ^ n) (A : ℕ) :
    ∃ B, A ≤ B ∧ ∃ Y : System σ ι S B, Y.domain = X.domain ∧ Y.reduced = X.reduced ∧
      ∀ s ξ i, Y.value s ξ i = F i (X.null s ξ) (X.form s ξ) := by
  obtain ⟨R, C, U, sub, dom, shift, bound⟩ := X.upper
  choose E hE using fun p : S × ι => X.exists_bound_on_forms (hF p.2) p.1
  choose D hD using fun i => (hF i).exists_uniform_local_factor_bound C
  obtain ⟨E₀, h_loc_16118⟩ := Finite.exists_le E
  obtain ⟨D₀, h_loc_8654⟩ := Finite.exists_le D
  obtain ⟨N, hN⟩ := exists_nat_ge (2 ^ n * D₀)
  have scale {s s' : S} {ξ coordinate_values : σ → ℂ} {c : ℂ} (h : X.null s ξ = c • X.null s' coordinate_values)
      (h' : X.form s ξ = c ^ k • X.form s' coordinate_values) :
      (fun i => F i (X.null s ξ) (X.form s ξ)) = c ^ n • fun i => F i (X.null s' coordinate_values) (X.form s' coordinate_values) :=
    funext fun i => by rw [h, h', (hF i).smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨B, hB⟩ : ∃ B, B = A + R + N + E₀ + Fintype.card σ + Fintype.card S + 1 := ⟨_, rfl⟩
  refine ⟨B, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := fun s ξ i => F i (X.null s ξ) (X.form s ξ)
      pos := by omega
      card_sym_square_le := by omega
      finite_and_card_torsion_phase_le := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      differential_identity := X.differential_identity
      sub_add_mem_lattice_of_weierstrass_eq := X.sub_add_mem_lattice_of_weierstrass_eq
      exists_bound_on_forms := fun s i => (hE (s, i)).mono ((h_loc_16118 _).trans (by omega))
      conjugate := fun s s' ξ hξ => ?_
      reduce := fun s ξ hξ => ?_
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨coordinate_values, h_loc_11991, c, c₀, h, h'⟩ := X.conjugate s s' ξ hξ
    exact ⟨coordinate_values, h_loc_11991, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  · obtain ⟨s', coordinate_values, h_loc_11991, c, c₀, h, h'⟩ := X.reduce s ξ hξ
    exact ⟨s', coordinate_values, h_loc_11991, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  have mem := shift ξ hξ B (by omega) t ht
  refine ⟨dom mem, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  obtain ⟨a, ha⟩ := X.lower s ξ hξ
  obtain ⟨j, hj⟩ := pure a
  have low : (1 / 2 : ℝ) ^ n ≤ ‖fun i => F i (X.null s ξ) (X.form s ξ)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    rw [hj, norm_pow]
    gcongr
  have size : (N : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  calc _ ≤ D₀ := (hD i _ _ (bound s _ mem).1 (bound s _ mem).2).trans (h_loc_8654 i)
    _ = 2 ^ n * D₀ * (1 / 2) ^ n := by rw [mul_right_comm, ← mul_pow]; simp
    _ ≤ B * (1 / 2) ^ n := by gcongr; exact hN.trans size
    _ ≤ _ := by gcongr

end ArithmeticAnalysis
