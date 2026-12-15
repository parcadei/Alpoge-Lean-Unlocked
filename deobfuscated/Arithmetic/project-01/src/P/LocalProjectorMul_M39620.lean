module
public import P.PrimeLocalProjectorEqZeroIff_M61682

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.power_nonresonance
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem prime_local_projector_congr (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    prime_local_projector v x hx = prime_local_projector v y hy := by
  subst h
  rfl

theorem projector_add (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    prime_local_projector v (x + y) h = prime_local_projector v x hx + prime_local_projector v y hy := by
  rw [prime_local_projector, prime_local_projector, prime_local_projector, ← map_add]
  rfl

theorem prime_local_projector_sub (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    prime_local_projector v (x - y) h = prime_local_projector v x hx - prime_local_projector v y hy := by
  rw [prime_local_projector, prime_local_projector, prime_local_projector, ← map_sub]
  rfl

theorem local_projector_mul (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    prime_local_projector v (x * y) h = prime_local_projector v x hx * prime_local_projector v y hy := by
  rw [prime_local_projector, prime_local_projector, prime_local_projector, ← map_mul]
  rfl

theorem prime_local_projector_one_1 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : prime_local_projector v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem prime_local_projector_zero (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : prime_local_projector v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem prime_local_projector_surjective (v : Valuation F ℝ≥0) (y : GradedCoefficientSystem v) : ∃ x, ∃ hx : v x ≤ 1, prime_local_projector v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem exists_graded_derivation_lift (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (GradedCoefficientSystem v) (GradedCoefficientSystem v),
      ∀ x (hx : v x ≤ 1), δ' (prime_local_projector v x hx) = prime_local_projector v (δ x) (hO x hx) := by
  classical
  let lift : GradedCoefficientSystem v → F := fun y => (prime_local_projector_surjective v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (prime_local_projector_surjective v y).choose_spec.choose
  have hres : ∀ y, prime_local_projector v (lift y) (hlift y) = y := fun y => (prime_local_projector_surjective v y).choose_spec.choose_spec
  let f : GradedCoefficientSystem v → GradedCoefficientSystem v := fun y => prime_local_projector v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (prime_local_projector v x hx) = prime_local_projector v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (prime_local_projector v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (prime_local_projector v x hx) - x) < 1 := by
      rw [← prime_local_projector_eq_zero_iff v _ hd, prime_local_projector_sub v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (prime_local_projector v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (prime_local_projector v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← prime_local_projector_sub v _ _ hδ, prime_local_projector_eq_zero_iff]
    exact h1
  have log_height_add_le_of_finrank_le : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := prime_local_projector_surjective v a
    obtain ⟨y, hy, rfl⟩ := prime_local_projector_surjective v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← projector_add v hx hy hxy, key, key, key, ← projector_add v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact prime_local_projector_congr v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f log_height_add_le_of_finrank_le).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := prime_local_projector_surjective v a
  obtain ⟨y, hy, rfl⟩ := prime_local_projector_surjective v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (prime_local_projector v x hx * prime_local_projector v y hy) =
    prime_local_projector v x hx * f (prime_local_projector v y hy) + prime_local_projector v y hy * f (prime_local_projector v x hx)
  rw [← local_projector_mul v hx hy hxy, key, key, key, ← local_projector_mul v hx (hO y hy) h1,
    ← local_projector_mul v hy (hO x hx) h2, ← projector_add v h1 h2 h3]
  refine prime_local_projector_congr v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra base_field F] {g : ℕ}

theorem projective_local_ring_criterion {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} (hP : LocallyScaledValuation s v) (δ : Derivation base_field F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, uniformizer_ne_zero_1, h_loc_6046, com_102⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := com_102 x (hS (by simp)) hx0
  have h_lt_175 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ h_lt_175 h_loc_6046.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have h_ne_zero_271 : v (algebraMap base_field F π) = s.v π := hP.const π
  have h_mem_690 : algebraMap base_field F π ≠ 0 := (map_ne_zero _).2 uniformizer_ne_zero_1
  have hle : v (x / algebraMap base_field F π) ≤ 1 := by
    rw [map_div₀, h_ne_zero_271, hn, div_le_one₀ h_lt_175]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h_lt_175 h_loc_6046.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap base_field F π * (x / algebraMap base_field F π) = x := by field_simp
  have e : δ x = algebraMap base_field F π * δ (x / algebraMap base_field F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, h_ne_zero_271]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) h_loc_6046

public theorem finite_independence_bound : graded_coefficient_valued_extension_condition := by
  intro h_le_6850 F _ _ s v g T hT hP
  classical
  have h_loc_22305 := h_le_6850 base_field F g T
  obtain ⟨D₀, hD⟩ := ((h_loc_22305.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D base_field F (T j) := by
    by_contra h
    apply h_loc_22305.2.1.1 hT.basis.1
    simp only [gram_form_eq_quadratic_of_sum, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D base_field F f = ∑ j, a j • KaehlerDifferential.D base_field F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => exists_graded_derivation_lift v (D₀ j) (hO j) fun x hx => projective_local_ring_criterion hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha transformed_vector_eigenvalue j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D base_field F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D base_field F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [prime_local_projector_congr v _ (by simp) (e.trans (if_pos rfl)), prime_local_projector_one_1]
    · rw [prime_local_projector_congr v _ (by simp) (e.trans (if_neg hij)), prime_local_projector_zero]
  · rw [(hdesc j).choose_spec]
    exact prime_local_projector_congr v _ _ (huniq f a transformed_vector_eigenvalue j)

end w_arith.AbelianHeights_1.Dual.power_nonresonance
