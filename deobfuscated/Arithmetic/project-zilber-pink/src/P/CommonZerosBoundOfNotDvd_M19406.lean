import P.ProjectiveGeneratorsTrdegBound_M63989

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MatrixSubmodule_2
open Matrix is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (OrthogonalMatrixSplitting)

theorem common_zeros_bound_of_not_dvd (hA : is_admissible_matrix.complex_span_of_rational_vectors.number_field_polynomial_condition_47) : is_admissible_matrix.complex_span_of_rational_vectors.card_common_zeros_le_of_not_dvd := by
  intro g r
  obtain ⟨isa_101, h_loc_24499⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (power_series_order_ideal g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * isa_101) * isa_101 + k₁ * isa_101 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_le_1846 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : is_admissible_matrix.is_projective_tensor_power g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = integral_tensor_pairing B B') ∨
      ∃ i j, a = is_term_fintype_sum i j}
  have h_loc_5334 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have blo_104 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := abs_symplectic_entry_le_one_2
      have h1 := abs_mul_entry_le (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abs_mul_entry_le B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) blo_104) hB i j
      have h2 := abs_mul_entry_le (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abs_mul_entry_le Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) blo_104) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, integral_tensor_pairing, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact abs_index_term_le i' j' i j (by exact_mod_cast h_le_1846)
  obtain ⟨-, -, W, -, -, -, h_arg_8455, hW, -, -⟩ := h_loc_24499 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_loc_5334 a ha, 1, 0, one_pos, h_le_1846, by simp⟩
  have h_loc_14619 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → tensor_subspace_condition χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_skew_coeff_mul] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * bilinear_operation_bound w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← map_bilinear_operation_rat, trace_mul_eq_sum _ hsym]
      have h := hχ' (integral_tensor_pairing B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_eq_zero_on_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, hlo_136⟩ := pro_100 W h_arg_8455
  have h_loc_5950 : ∀ l, (χ l).IsSymm := fun l => (h_loc_14619 _ (hχ l).1).1
  have h_le_8360 : (X₁ + 2) ^ isa_101 ≤ (X + 2) ^ (k₁ * isa_101) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ isa_101
    rw [hX₁, hk₁]; exact uniform_polynomial_relations m₀ X
  refine ⟨χ, fun l => ⟨h_loc_14619 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ isa_101 ≤ (X + 2) ^ c :=
      h_le_8360.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ isa_101 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_loc_24771 hs hXY hsY lattice_period_condition_holds
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ isa_101 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_le_4463 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_le_3778 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = is_term_fintype_sum i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_smul_entry_le b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact abs_index_term_le i' j' i j (by exact_mod_cast h_le_4463)
  have h_loc_16074 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, h_loc_23350, h_loc_7203⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_le_5655 : e ≤ Y := by exact_mod_cast h_loc_23350
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_le_5655 h_loc_24771
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_loc_7203 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [weighted_matrix_sum_linear, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [trace_mul_eq_sum _ (h_loc_5950 l)]
        ring
    · exact ⟨1, 0, one_pos, h_le_4463, by rw [sum_skew_coeff_mul, symm_apply_1 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_arg_8703, hL, log_height_le_of_size_bound, hK⟩ := h_loc_24499 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_le_3778)) (fun A hA => ⟨hS A hA, h_loc_16074 A hA⟩)
  have h_le_786 : (X₂ + 2) ^ isa_101 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_loc_9699 : N₁ ≤ (Y + 2) ^ (k₁ * isa_101) := by
      rw [hN₁]; exact h_le_8360.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * isa_101) := by
      rw [pow_add, hX₂]
      exact (add_two_pow_le_pow (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_loc_9699)
    calc (X₂ + 2) ^ isa_101 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * isa_101)) ^ isa_101 := Nat.pow_le_pow_left h1 isa_101
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * isa_101) * isa_101) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have tan_101 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_loc_25055 : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_le_of_size_bound (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_skew_coeff_mul (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [symm_apply_1 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' tan_101] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_le_786, fun i j => (hzb i j).trans (by exact_mod_cast h_le_786),
    finite_index_span_condition_mono h_arg_8703 h_le_786, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [projective_realization_bound, Matrix.smul_apply, Matrix.map_apply, h_loc_25055 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_skew_coeff_mul] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [weighted_matrix_sum_linear]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← trace_mul_eq_sum _ (h_loc_5950 l), (h_loc_14619 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_skew_coeff_mul, symm_apply_1 (transpose_bilinear_operation w w') i j, sub_self]
  · have exists_uniform_residue_bound : ∀ i j, (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (projective_realization_bound q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [exists_uniform_residue_bound]
    exact log_height_le_of_size_bound a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← map_bilinear_operation_rat, trace_mul_eq_sum _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_skew_coeff_mul]; simp only [Matrix.map_apply]; rw [symm_apply_1 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hlo_136 hW')
    obtain ⟨N, hN, m, hm⟩ := exists_common_denominator_of_transcendental t
    have h_loc_23821 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_loc_576 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h_loc_23821 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => trace_mul_eq_sum _ (h_loc_5950 l) s
      simp only [e1]
      rw [← weighted_matrix_sum_linear m χ s, ← hβ, trace_mul_eq_sum _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_loc_576 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := lattice_period_condition_holds m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, h_loc_23350, h_loc_7203⟩ := hx
          rw [← weighted_matrix_sum_linear x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, h_loc_23350, h_loc_7203⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← weighted_matrix_sum_linear m χ S'] at hz
    simp only [h_loc_576 ℚ] at hz
    rw [trace_mul_eq_sum _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
