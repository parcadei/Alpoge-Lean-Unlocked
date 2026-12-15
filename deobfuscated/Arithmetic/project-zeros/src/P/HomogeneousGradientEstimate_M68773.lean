module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.WeightedMultiset

def AuxiliarySizeBounds (r₁ r₂ N : ℕ) (M : Multiset (ℕ × ℕ)) : Prop := (∀ t ∈ M, t.1 ≤ r₁ ∧ t.2 ≤ r₂) ∧ Multiset.card M ≤ N

theorem auxiliary_bounds_of_card_le {r₁ r₂ N : ℕ} {S : Multiset (ℕ × ℕ)} (h1 : ∀ t ∈ S, t.1 ≤ r₁ ∧ t.2 ≤ r₂)
    (h2 : Multiset.card S ≤ N) : AuxiliarySizeBounds r₁ r₂ N S :=
  And.intro h1 h2

def homogeneous_gradient_estimate (c k : ℕ) : Multiset (ℕ × ℕ) := (Multiset.range k).map fun j => (c, j + 1)

theorem gradient_zero_eq_bot (c : ℕ) : homogeneous_gradient_estimate c 0 = 0 := by simp [homogeneous_gradient_estimate]

theorem gradient_multiset_succ (c k : ℕ) : homogeneous_gradient_estimate c (k + 1) = (c, k + 1) ::ₘ homogeneous_gradient_estimate c k := by
  simp [homogeneous_gradient_estimate, Multiset.range_succ]

theorem card_gradient_multiset (c k : ℕ) : Multiset.card (homogeneous_gradient_estimate c k) = k := by simp [homogeneous_gradient_estimate]

theorem pair_bounds_cons {r₁ r₂ a b : ℕ} {S : Multiset (ℕ × ℕ)} (ha : a ≤ r₁) (hb : b ≤ r₂)
    (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ (a, b) ::ₘ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_cons.1 hu with rfl | hu
  · exact ⟨ha, hb⟩
  · exact hS u hu

theorem coordinate_bounds_multiset_add {r₁ r₂ : ℕ} {S T : Multiset (ℕ × ℕ)} (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hT : ∀ u ∈ T, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ S + T, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_add.1 hu with hu | hu
  · exact hS u hu
  · exact hT u hu

theorem gradient_multiset_coordinates_le {r₁ r₂ c k : ℕ} (hc : c ≤ r₁) (hk : k ≤ r₂) :
    ∀ u ∈ homogeneous_gradient_estimate c k, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  simp only [homogeneous_gradient_estimate, Multiset.mem_map, Multiset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨hc, show j + 1 ≤ r₂ by omega⟩

theorem filtration_polynomial_data {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (c : ℕ) (hc : c ≤ r₁) (k : ℕ)
    (hk : k ≤ r₂) (hN : Multiset.card X + k ≤ N) : φ X ≤ φ (X + homogeneous_gradient_estimate c k) + k * δ := by
  induction k with
  | zero => simp [gradient_zero_eq_bot]
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := log_height_add_le_of_finrank_le (X + homogeneous_gradient_estimate c k) (c, k + 1)
      (auxiliary_bounds_of_card_le (pair_bounds_cons hc hk (coordinate_bounds_multiset_add hX (gradient_multiset_coordinates_le hc (by omega))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_gradient_multiset]; omega))
    rw [gradient_multiset_succ, Multiset.add_cons]
    push_cast
    linarith

theorem shift {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxiliarySizeBounds r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (k : ℕ) (hk : k + 1 ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + k + 3 ≤ N) :
    φ ((c + 1, k + 1) ::ₘ (X + homogeneous_gradient_estimate c k)) ≤ φ (X + homogeneous_gradient_estimate c (k + 1)) + (k + 3) * δ := by
  induction k generalizing X with
  | zero =>
    have h1 := log_height_add_le_of_finrank_le ((c + 1, 1) ::ₘ X) (c, 0)
      (auxiliary_bounds_of_card_le (pair_bounds_cons (by omega) (by omega) (pair_bounds_cons hc (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h2 := hswap X c 0
      (auxiliary_bounds_of_card_le (pair_bounds_cons hc hk (pair_bounds_cons (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h3 := h_loc_874 ((c, 1) ::ₘ X) (c + 1, 0)
      (auxiliary_bounds_of_card_le (pair_bounds_cons hc (by omega) (pair_bounds_cons (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega)) (Or.inr rfl)
    rw [Multiset.cons_swap] at h1
    rw [gradient_multiset_succ]
    simp only [gradient_zero_eq_bot, add_zero, Multiset.add_cons, Nat.cast_zero, zero_add] at h1 h2 h3 ⊢
    linarith
  | succ k ih =>
    have hlo_119 := hswap (X + homogeneous_gradient_estimate c k) c (k + 1)
      (auxiliary_bounds_of_card_le (pair_bounds_cons hc hk (pair_bounds_cons (by omega) (by omega)
        (coordinate_bounds_multiset_add hX (gradient_multiset_coordinates_le (by omega) (by omega)))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_gradient_multiset]; omega))
    have hi := ih (by omega) ((c, k + 1 + 1) ::ₘ X) (pair_bounds_cons (by omega) hk hX)
      (by simp only [Multiset.card_cons]; omega)
    have e1 : X + homogeneous_gradient_estimate c (k + 1) = (c, k + 1) ::ₘ (X + homogeneous_gradient_estimate c k) := by
      rw [gradient_multiset_succ, Multiset.add_cons]
    have e2 : ((c, k + 1 + 1) ::ₘ X) + homogeneous_gradient_estimate c k = (c, k + 1 + 1) ::ₘ (X + homogeneous_gradient_estimate c k) :=
      Multiset.cons_add _ _ _
    have spe_100 : ((c, k + 1 + 1) ::ₘ X) + homogeneous_gradient_estimate c (k + 1) = X + homogeneous_gradient_estimate c (k + 1 + 1) := by
      rw [Multiset.cons_add, gradient_multiset_succ c (k + 1), Multiset.add_cons]
    rw [e2, spe_100] at hi
    rw [e1]
    push_cast at hi ⊢
    linarith

theorem eventually_plane_integral_estimate {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxiliarySizeBounds r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + b + 2 ≤ N) :
    φ (X + homogeneous_gradient_estimate (c + 1) b) ≤ φ (X + homogeneous_gradient_estimate c b) + b * (b + 2) * δ := by
  induction b generalizing X with
  | zero => simp [gradient_zero_eq_bot]
  | succ b ih =>
    have hi := ih (by omega) ((c + 1, b + 1) ::ₘ X) (pair_bounds_cons hc hb hX)
      (by simp only [Multiset.card_cons]; omega)
    have hs := shift log_height_add_le_of_finrank_le h_loc_874 hswap c hc b hb X hX (by omega)
    have e : ((c + 1, b + 1) ::ₘ X) + homogeneous_gradient_estimate c b = (c + 1, b + 1) ::ₘ (X + homogeneous_gradient_estimate c b) :=
      Multiset.cons_add _ _ _
    rw [e] at hi
    rw [gradient_multiset_succ (c + 1) b, Multiset.add_cons, ← Multiset.cons_add]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hδ]

theorem ten_variable_degree_induction {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxiliarySizeBounds r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hN : Multiset.card X + b + 2 ≤ N) (c : ℕ) (hc : c ≤ r₁) :
    φ (X + homogeneous_gradient_estimate c b) ≤ φ (X + homogeneous_gradient_estimate 0 b) + c * (b * (b + 2)) * δ := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := eventually_plane_integral_estimate hδ log_height_add_le_of_finrank_le h_loc_874 hswap c hc b hb X hX hN
    have h2 := ih (by omega)
    push_cast
    nlinarith

theorem clear {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (b : ℕ) (hb : b ≤ r₂)
    (hN : Multiset.card X + b ≤ N) : φ (X + homogeneous_gradient_estimate 0 b) ≤ φ X + b * δ := by
  induction b with
  | zero => simp [gradient_zero_eq_bot]
  | succ b ih =>
    have h1 := h_loc_874 (X + homogeneous_gradient_estimate 0 b) (0, b + 1)
      (auxiliary_bounds_of_card_le (pair_bounds_cons (Nat.zero_le _) hb (coordinate_bounds_multiset_add hX (gradient_multiset_coordinates_le (Nat.zero_le _)
        (by omega)))) (by simp only [Multiset.card_cons, Multiset.card_add, card_gradient_multiset]; omega))
      (Or.inl rfl)
    have h2 := ih (by omega) (by omega)
    rw [gradient_multiset_succ, Multiset.add_cons]
    push_cast
    linarith

theorem auxiliary_multiset_induction {r₁ r₂ n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + 1 ≤ n) :
    φ ((r₁, r₂) ::ₘ X) ≤ φ X + 4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have hr1 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have rea_104 : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  by_cases h0 : r₁ = 0 ∨ r₂ = 0
  · have h := h_loc_874 X (r₁, r₂) (auxiliary_bounds_of_card_le (pair_bounds_cons le_rfl le_rfl hX)
      (by simp only [Multiset.card_cons]; omega)) h0
    have hC : (1 : ℝ) ≤ 4 * (r₁ + 1) * (r₂ + 1) ^ 2 := by
      nlinarith [mul_nonneg hr1 rea_104, mul_nonneg rea_104 rea_104, mul_nonneg hr1 (mul_nonneg rea_104 rea_104)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hδ]
  · push_neg at h0
    obtain ⟨c, rfl⟩ : ∃ c, r₁ = c + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    have hf := filtration_polynomial_data log_height_add_le_of_finrank_le ((c + 1, k + 1) ::ₘ X) (pair_bounds_cons le_rfl le_rfl hX) c (by omega) k
      (by omega) (by simp only [Multiset.card_cons]; omega)
    rw [Multiset.cons_add] at hf
    have hs := shift log_height_add_le_of_finrank_le h_loc_874 hswap c le_rfl k le_rfl X hX (by omega)
    have hd := ten_variable_degree_induction hδ log_height_add_le_of_finrank_le h_loc_874 hswap (k + 1) le_rfl X hX (by omega) c (by omega)
    have hc := clear h_loc_874 X hX (k + 1) le_rfl (by omega)
    push_cast at hd hc ⊢
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_loc_16179 : (0 : ℝ) ≤ 4 * ((c : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1) ^ 2 -
        ((k : ℝ) + ((k : ℝ) + 3) + (c : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2)) + ((k : ℝ) + 1)) := by
      nlinarith [mul_nonneg hc0 (sq_nonneg ((k : ℝ) + 2)), sq_nonneg (k : ℝ)]
    nlinarith [mul_nonneg h_loc_16179 hδ]

theorem multiset_height_step_bound (r₁ r₂ n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (φ : Multiset (ℕ × ℕ) → ℝ) (h0 : φ 0 = 0)
    (log_height_add_le_of_finrank_le : ∀ M t, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_loc_874 : ∀ M t, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ) :
    φ (n • {(r₁, r₂)}) ≤ 4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have key : ∀ m, m ≤ n →
      φ (Multiset.replicate m (r₁, r₂)) ≤ m * (4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := auxiliary_multiset_induction hδ log_height_add_le_of_finrank_le h_loc_874 hswap (Multiset.replicate m (r₁, r₂))
        (fun u hu => by rw [Multiset.eq_of_mem_replicate hu]; exact ⟨le_rfl, le_rfl⟩)
        (by rw [Multiset.card_replicate]; omega)
      have h2 := ih (by omega)
      rw [Multiset.replicate_succ]
      push_cast
      linarith
  rw [Multiset.nsmul_singleton]
  exact (key n le_rfl).trans_eq (by ring)

end ExtendedRiemannHypothesis_1.WeightedMultiset

end
