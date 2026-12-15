module

public import P.AevalMapSubring_M08949
public import P.IntegerScaleCutoff_M33881

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def separation_threshold (β₁ η : ℝ) : ℕ := (integer_scale_cutoff β₁ η).toNat

theorem exists_bounded_support_cutoff {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : integer_count_condition β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < separation_threshold β₁ η) ∧ (separation_threshold β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < integer_scale_cutoff β₁ η := by unfold integer_scale_cutoff; exact Int.ceil_pos.mpr hpos
  have hE : ((separation_threshold β₁ η : ℕ) : ℤ) = integer_scale_cutoff β₁ η := by unfold separation_threshold; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, val_151⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr val_151
    unfold integer_scale_cutoff
    rw [Int.lt_ceil]
    linarith
  · have hR : ((separation_threshold β₁ η : ℕ) : ℝ) = ((integer_scale_cutoff β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold integer_scale_cutoff
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem card_fiber_eq (D : IndexedGrowthParameters F) (n : ℕ) (t : Fin (D.is_admissible_complex_vector n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have h_loc_4613 : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold IndexedGrowthParameters.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold IndexedGrowthParameters.ρ
      split_ifs with hex
      · rw [D.injective_at_each_index n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [h_loc_4613, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.injective_at_each_index n h)]
  simp

theorem weighted_count_nonneg {G : Type*} (D : IndexedGrowthParameters F) (h_loc_4083 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ polynomial_representation_bound (G := G) (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ τ b n j ∧
      polynomial_representation_bound (G := G) (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ τ b n j ≤ n := by
  have h_loc_5629 : ∀ o : Option (Fin (D.is_admissible_complex_vector n)),
      0 ≤ option_extend_zero (galois_coordinate_value D h_loc_4083 n) o j ∧ option_extend_zero (galois_coordinate_value D h_loc_4083 n) o j ≤ n := by
    rintro (_ | t)
    · simp [option_extend_zero]
    · simp only [option_extend_zero, galois_coordinate_value, aeval_map_subring]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [polynomial_representation_bound]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (h_loc_5629 _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, option_extend_zero (galois_coordinate_value D h_loc_4083 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (h_loc_5629 _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem weighted_count_tail_bound {G : Type*} (D : IndexedGrowthParameters F) (h_loc_4083 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : h_loc_4083 ≤ j) :
    polynomial_representation_bound (G := G) (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ τ b n j = 0 := by
  simp only [polynomial_representation_bound]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [option_extend_zero, galois_coordinate_value, aeval_map_subring]
    have : D.g n t ((h_loc_4083 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem weighted_count_sum_le {G : Type*} (D : IndexedGrowthParameters F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < separation_threshold β₁ η) (hK : 1 ≤ D.is_admissible_complex_vector n) (J : ℕ)
    (blo_104 : separation_threshold β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        polynomial_representation_bound (G := G) (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D (separation_threshold β₁ η)) D.ρ τ b n j =
      (D.Q n * D.is_admissible_complex_vector n : ℕ) / (Fintype.card F : ℝ) * weighted_multiplicity_sum_1 β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.is_admissible_complex_vector n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.is_admissible_complex_vector n ≠ 0)
  have ha : ∀ j, polynomial_representation_bound (G := G) (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D (separation_threshold β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((separation_threshold β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [polynomial_representation_bound]
    rw [sum_option_of_constant_fibers (card_fiber_eq D n) (fun o => option_extend_zero (galois_coordinate_value D (separation_threshold β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have eva_108 : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k eva_108).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((separation_threshold β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (separation_threshold β₁ η), f ((separation_threshold β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) blo_104)) fun j hj h_loc_17870 => h0 _ ?_
    simp only [Finset.mem_range] at hj h_loc_17870
    omega
  have s2 : ∑ j ∈ Finset.range (separation_threshold β₁ η), f ((separation_threshold β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (separation_threshold β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (separation_threshold β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have mul_vec_eq_zero_of_det_ne_zero : ∑ j ∈ Finset.range (separation_threshold β₁ η), f j = ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, separation_threshold]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
  simp only [weighted_multiplicity_sum_1, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
