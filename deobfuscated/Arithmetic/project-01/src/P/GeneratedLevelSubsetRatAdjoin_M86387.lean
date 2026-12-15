module
public import P.EffectiveFormBoundMono_M59263

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem exists_nat_mul_mem_subring_closure {ι : Type} (w : ι → K) {x : K} (hx : x ∈ rat_adjoin_range w) :
    ∃ M : ℕ, 0 < M ∧ (M : K) * x ∈ Subring.closure (Set.range w) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : K) * algebraMap ℚ K q = (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def]
      field_simp
    rw [h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, h_le_69⟩ := hx
    obtain ⟨M', hM', h_loc_24416⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) h_le_69) (mul_mem (natCast_mem _ _) h_loc_24416)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, h_le_69⟩ := hx
    obtain ⟨M', hM', h_loc_24416⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem h_le_69 h_loc_24416

theorem generated_level_subset_rat_adjoin {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ generated_subring_at_level N w) : x ∈ rat_adjoin_range w := by
  have h : generated_subring_at_level N w ≤ (rat_adjoin_range w).toSubring := by
    rw [generated_subring_at_level, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (rat_adjoin_range w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem exists_siegel_family_coefficients (hK : integral_field_extension_condition_2 G) (E : FinitelyIndexedField) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.Inv_100 g w) (wed_100 : E.Inv_100 g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, Bounded_1 (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ rat_adjoin_range w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ rat_adjoin_range w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, hme_100, szp_100⟩ := hK E g ι κ μ w v hw wed_100 hκ
  refine ⟨b, hb, hme_100, fun a ha hs => ?_⟩
  choose M first_period_eq hM using fun j => exists_nat_mul_mem_subring_closure w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => first_period_eq j
  have lie_103 : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ generated_subring_at_level ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h_loc_17493 : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (first_period_eq j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr lie_103
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have tan_101 : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := szp_100 _ lie_103 (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => generated_level_subset_rat_adjoin w _ (c i).2, hc⟩

end w_arith.number_field_absolute_value_condition_33.Order
