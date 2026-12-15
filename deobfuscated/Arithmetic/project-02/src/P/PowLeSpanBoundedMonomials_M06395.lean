import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

namespace local_height_hypothesis

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem map_valuation_witness {A B : Set F} (f : F → F) (log_height_add_le_of_finrank_le : ∀ a a', f (a + a') = f a + f a')
    (aeval_smul_of_homogeneous_2 : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ exists_simultaneous_valuation_witness (hom_100 b) B) {a : F}
    (h : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A) : f a ∈ exists_simultaneous_valuation_witness (hom_100 b) B :=
  map_mem_valuation_witness (b := b) { toFun := f, map_add' := log_height_add_le_of_finrank_le, map_smul' := aeval_smul_of_homogeneous_2 } hf h

theorem derivation_on_valuation_witness (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range e)) (hy : y ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range e))
    (hz : z ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range e')) : (x * D y - y * D x) * z ∈ exists_simultaneous_valuation_witness (hom_100 b) T := by
  refine map_valuation_witness (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine map_valuation_witness (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine map_valuation_witness (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact mem_valuation_witness (hT i i' l)

theorem mul_mem_of_add_weights {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range e)) : c * y ∈ exists_simultaneous_valuation_witness (hom_100 b) T := by
  refine map_valuation_witness (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact mem_valuation_witness (hT l)

theorem smul_mem_of_projector_data {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range e)) : q • y ∈ exists_simultaneous_valuation_witness (hom_100 b) T := by
  refine map_valuation_witness (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact mem_valuation_witness (hT l)

theorem finite_place_le_one_of_mem {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem pow_le_span_bounded_monomials {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end local_height_hypothesis

open local_height_hypothesis in
theorem finite_absolute_value : local_height_hypothesis := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG height_bound_prod hφ h_loc_4822
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have h_loc_7572 := hG 17 (by simp)
  have h_le_6153 := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have h_le_4497 : b (κ ^ 3) ≤ 1 := pow_le_span_bounded_monomials hκ 3
  unfold homogeneous_relations_of_aeval_kernel
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact valuation_witness_smul (finite_place_le_one_of_mem hμ h_le_4497) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := h_loc_4822 _ (h_le_6153.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine map_valuation_witness (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact derivation_on_valuation_witness X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (h_loc_7572.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact valuation_witness_smul h_le_4497 (mul_mem_of_add_weights (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (h_le_6153.2 _ hh))
      · by_cases tan_101 : q = 0
        · have hq' : q' = 0 := by
            rw [tan_101, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact valuation_witness_zero
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' tan_101).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ exists_ball_differentiable_scaled_chart X b 32 := height_bound_prod ⟨_, h2.1 i, h, hh, rfl⟩
          exact valuation_witness_smul (finite_place_le_one_of_mem ht (pow_le_span_bounded_monomials hκ 2)) (smul_mem_of_projector_data q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end w_arith.ValuedFieldExtensions_5.Loc
