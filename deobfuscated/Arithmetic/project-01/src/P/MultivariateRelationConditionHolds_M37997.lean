module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

def augment_matrix_1 {R μ ι κ : Type} [Zero R] [DecidableEq μ] (A : Matrix μ ι R) (f : κ → R) :
    Matrix μ (ι ⊕ μ × κ) R :=
  Matrix.of fun m s => Sum.elim (fun i => A m i) (fun p => if m = p.1 then f p.2 else 0) s

theorem map_augmented_matrix {R S μ ι κ : Type} [CommRing R] [CommRing S] [DecidableEq μ] (ρ : R →+* S)
    (A : Matrix μ ι R) (f : κ → R) : (augment_matrix_1 A f).map ρ = augment_matrix_1 (A.map ρ) (ρ ∘ f) := by
  ext m s
  cases s with
  | inl i => simp [augment_matrix_1]
  | inr p => by_cases h : m = p.1 <;> simp [augment_matrix_1, h]

theorem augmented_matrix_mul_vec_apply {R μ ι κ : Type} [CommRing R] [DecidableEq μ] [Fintype μ] [Fintype ι] [Fintype κ]
    (A : Matrix μ ι R) (f : κ → R) (v : ι ⊕ μ × κ → R) (m : μ) :
    (augment_matrix_1 A f *ᵥ v) m = (A *ᵥ (v ∘ Sum.inl)) m + ∑ j, f j * v (Sum.inr (m, j)) := by
  simp [augment_matrix_1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ite_mul]

theorem multivariate_relation_condition_holds_1 : multivariate_relation_condition_19 := by
  intro G G' hL hS g σ μ ι κ _ _ _ _ A f hA hκ hf
  classical
  have hG := hL.1
  have hg₀ : G (g + g * g) ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have h1 : g ≤ G^[1] g := hG.up h0 (by norm_num)
    have h2 : g + g * g ≤ G^[2] g := hG.lev_100 h1 (hG.mat_101 h0 h0)
    exact hL.le (hG.apply_le_iterate_succ h2) (by norm_num)
  have hμ : card μ ≤ g := by have := hA.1; omega
  have h_loc_18716 : projective_point_field_condition (g + g * g) (augment_matrix_1 A f) := by
    refine ⟨?_, fun m s => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod]
      have := hA.1
      have := Nat.mul_le_mul hμ hκ
      omega
    · cases s with
      | inl i => exact (bombieri_lang_height_conjecture_holds_1 σ σ g _ _ 0).1 (by omega) (hA.2 m i)
      | inr p =>
        by_cases h : m = p.1
        · simpa [augment_matrix_1, h] using (bombieri_lang_height_conjecture_holds_1 σ σ g _ _ 0).1 (by omega) (hf p.2)
        · simpa [augment_matrix_1, h] using (bombieri_lang_height_conjecture_holds_1 σ σ (g + g * g) 0 0 0).2.1
  obtain ⟨n, B', hB', hAB', hme_100⟩ := hS (g + g * g) σ μ (ι ⊕ μ × κ) (augment_matrix_1 A f) h_loc_18716
  refine ⟨n, B'.submatrix Sum.inl id, ⟨?_, fun i l => (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 hg₀ (hB'.2 _ _)⟩, ?_, ?_⟩
  · have := hB'.1
    simp only [Fintype.card_sum, Fintype.card_prod] at this
    omega
  · intro m l
    have key := augmented_matrix_mul_vec_apply A f (fun s => B' s l) m
    have h0 : (augment_matrix_1 A f *ᵥ fun s => B' s l) m = 0 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAB' m) l
    have hAB : (A * B'.submatrix Sum.inl id) m l = -∑ j, B' (Sum.inr (m, j)) l * f j := by
      have e : (A * B'.submatrix Sum.inl id) m l = (A *ᵥ ((fun s => B' s l) ∘ Sum.inl)) m := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [e, eq_neg_iff_add_eq_zero, ← h0, key]
      simp [mul_comm]
    rw [hAB]
    exact neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · intro Λ _ hunit x hx
    have h_loc_11524 : IsUnit ((G (g + g * g))! : Λ) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hg₀)) hunit
    choose c hc using fun m => Ideal.mem_span_range_iff_exists_fun.mp (hx m)
    let x' : ι ⊕ μ × κ → MvPolynomial σ Λ := Sum.elim x fun p => -c p.1 p.2
    have hx' : (augment_matrix_1 A f).map (map_int_coefficients Λ) *ᵥ x' = 0 := by
      rw [map_augmented_matrix]
      funext m
      rw [augmented_matrix_mul_vec_apply]
      have e : x' ∘ Sum.inl = x := rfl
      rw [e, ← hc m]
      simp [x', mul_comm]
    obtain ⟨z, hz⟩ := hme_100 Λ trivial h_loc_11524 x' hx'
    refine ⟨z, funext fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, x'] using congrFun hz (Sum.inl i)

end w_arith.number_field_absolute_value_condition_33
