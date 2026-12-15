module
public import P.ProjectiveImageCriterion_M90199
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_zero_1 {σ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hB hg, hz⟩

theorem invariant_siegel_family_mono_2 {E : FinitelyIndexedField} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.Inv_100 g w) (hg : g ≤ g') :
    E.Inv_100 g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => alg_111 (h.2.2 l) hg⟩

theorem adjoin_root_elim_eq {ι K : Type} [Field K] [CharZero K] (w : ι → K) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ gen w := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ (Set.range w) ⟨i, rfl⟩)

theorem exists_integer_polynomial_clear_denominators_3 {ι K : Type} [Field K] [CharZero K] (w : ι → K) {z : K}
    (hz : z ∈ rat_adjoin_range w) : ∃ d : ℕ, 0 < d ∧ ∃ P : MvPolynomial ι ℤ, (d : K) * z = aeval w P := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, X i, by simp⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, C r.num, ?_⟩
    have h : ((r.den : ℚ) * r : ℚ) = r.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num r
    have h' := congrArg (fun q : ℚ => (q : K)) h
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h'
    simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def] using h'
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, C (d₂ : ℤ) * P₁ + C (d₁ : ℤ) * P₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    linear_combination (d₂ : K) * e₁ + (d₁ : K) * e₂
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, P₁ * P₂, ?_⟩
    simp only [map_mul, Nat.cast_mul]
    linear_combination ((d₂ : K) * y) * e₁ + aeval w P₁ * e₂

private theorem exists_common_denominator_of_log_height {ι κ K : Type} [Fintype κ] [Field K] [CharZero K] (w : ι → K)
    (a : κ → rat_adjoin_range w) : ∃ D : ℕ, 0 < D ∧ ∃ P : κ → MvPolynomial ι ℤ, ∀ j, (D : K) * a j = aeval w (P j) := by
  choose d hd P hP using fun j => exists_integer_polynomial_clear_denominators_3 w (a j).2
  classical
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun j => C (((∏ j, d j) / d j : ℕ) : ℤ) * P j, fun j => ?_⟩
  have hdvd : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hcast : ((((∏ j, d j) / d j : ℕ)) : K) * (d j : K) = ((∏ j, d j : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  simp only [map_mul, map_natCast, ← hP j]
  rw [← hcast, mul_assoc]

theorem integral_descent_condition_holds : integral_descent_condition_4 := by
  intro G G' hL h_loc_3778 lattice_period_condition_holds h_arg_7521
  have hG : Num_100 G := hL.1
  have h_loc_1647 : polynomial_elimination_principle G := h_loc_3778.2.2.1
  intro E g ι κ μ _ _ _ w v x hw wed_100 hx hκ ⟨a, ha⟩
  classical
  let v' : Option κ × μ → E.K := fun p => p.1.elim (x p.2) fun j => v (j, p.2)
  have h_le_7478 : g < G g := hG.weight_lt_of_boundary_bound g
  have h_loc_11684 : E.Inv_100 (G g) v' := by
    refine ⟨hw.1.trans h_le_7478.le, ?_, ?_⟩
    · have h1 : card (κ × μ) ≤ g := wed_100.2.1
      have h2 : card μ ≤ g := hx.2.1
      have h3 : g + g ≤ G g := by simpa using hG.lev_100 (i := 0) (b := g) le_rfl le_rfl
      simp only [card_prod, card_option] at h1 ⊢
      nlinarith
    · rintro ⟨_ | j, s⟩
      · exact alg_111 (hx.2.2 s) h_le_7478.le
      · exact alg_111 (wed_100.2.2 (j, s)) h_le_7478.le
  obtain ⟨m, A, hA, hiff⟩ := h_arg_7521 E (G g) ι (Option κ) μ w v' (invariant_siegel_family_mono_2 hw h_le_7478.le) h_loc_11684
    (by simp only [card_option]; omega)
  obtain ⟨f, hf, hgen⟩ := lattice_period_condition_holds E (G g) ι w (invariant_siegel_family_mono_2 hw h_le_7478.le)
  have height_bihomogeneous_le : ∀ i, ∑ j : κ, aeval w (A i (some j)) * (a j : E.K) = aeval w (A i none) := by
    have hmem : ∀ o : Option κ, (o.elim (-1) fun j => (a j : E.K)) ∈ gen w := by
      rintro (_ | j)
      · exact neg_mem (one_mem _)
      · exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (a j).2
    have hme_100 := (hiff _ hmem).1 fun s => by simp [v', Fintype.sum_option, ha s]
    intro i
    have hi := hme_100 i
    simp only [Fintype.sum_option, Option.elim] at hi
    linear_combination hi
  obtain ⟨D, hD, P, hP⟩ := exists_common_denominator_of_log_height w a
  let F : Fin m → MvPolynomial ι ℤ := fun i => ∑ j, A i (some j) * P j - (D : MvPolynomial ι ℤ) * A i none
  have h_mem_713 : ∀ i, F i ∈ witt_constraint_polynomials w := by
    intro i
    rw [RingHom.mem_ker]
    simp only [F, map_sub, map_sum, map_mul, map_natCast, ← hP]
    rw [← height_bihomogeneous_le i, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose e he using fun i => hgen (F i) (h_mem_713 i)
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (he i)
  let M : Matrix (Fin m) (κ ⊕ Fin m × Fin (G (G g))) (MvPolynomial ι ℤ) :=
    Matrix.of fun i col => Sum.elim (fun j => A i (some j)) (fun p => if p.1 = i then f p.2 else 0) col
  let b : Fin m → MvPolynomial ι ℤ := fun i => A i none
  have hn2 : (G (G g) + 2) ^ 2 ≤ G (G (G g)) := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G (G g)))
  have h_loc_18716 : projective_point_field_condition (G (G (G g))) M := by
    refine ⟨?_, ?_⟩
    · have h := hA.1
      simp only [card_sum, card_prod, card_fin, card_option] at h ⊢
      have hm : m ≤ (G (G g)) := by omega
      nlinarith [Nat.mul_le_mul_right (G (G g)) hm]
    · rintro i (j | ⟨i', k⟩)
      · exact effective_form_bound_mono (hA.2 i (some j)) (hG.weight_lt_of_boundary_bound (G (G g))).le
      · simp only [M, Matrix.of_apply, Sum.elim_inr]
        split_ifs
        · exact effective_form_bound_mono (hf k).2 (hG.weight_lt_of_boundary_bound (G (G g))).le
        · exact bounded_zero_1 _
  have hb : ∀ i, Bounded_1 (G (G (G g))) (b i) := fun i => effective_form_bound_mono (hA.2 i none) (hG.weight_lt_of_boundary_bound (G (G g))).le
  have h_exists_24 : ∃ y, M.map (map_int_coefficients ℚ) *ᵥ y = map_int_coefficients ℚ ∘ b := by
    refine ⟨Sum.elim (fun j => C (1 / (D : ℚ)) * map_int_coefficients ℚ (P j))
      (fun p => -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e p.1 : ℕ) : ℚ))) * map_int_coefficients ℚ (c p.1 p.2))), ?_⟩
    funext i
    have hFi : map_int_coefficients ℚ (F i) = ∑ j, map_int_coefficients ℚ (A i (some j)) * map_int_coefficients ℚ (P j) -
        (D : MvPolynomial ι ℚ) * map_int_coefficients ℚ (A i none) := by
      simp only [F, map_sub, map_sum, map_mul, map_natCast]
    have hci : ∑ k, map_int_coefficients ℚ (c i k) * map_int_coefficients ℚ (f k) =
        (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) * map_int_coefficients ℚ (F i) := by
      have h := congrArg (map_int_coefficients ℚ) (hc i)
      simp only [map_sum, map_mul, nsmul_eq_mul, map_natCast] at h
      exact h
    have hCD : C (1 / (D : ℚ)) * (D : MvPolynomial ι ℚ) = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul, one_div, inv_mul_cancel₀ (by positivity), C_1]
    have hE : C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) =
        C (1 / (D : ℚ)) := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul]
      congr 1
      have : (((G (G g)) ! ^ e i : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    simp only [mulVec, dotProduct, Matrix.map_apply, M, b, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_prod_type, Function.comp_apply, apply_ite (map_int_coefficients ℚ), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hFi] at hci
    have hX : ∑ j, map_int_coefficients ℚ (A i (some j)) * (C (1 / (D : ℚ)) * map_int_coefficients ℚ (P j)) =
        C (1 / (D : ℚ)) * ∑ j, map_int_coefficients ℚ (A i (some j)) * map_int_coefficients ℚ (P j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hY : ∑ k, map_int_coefficients ℚ (f k) * -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * map_int_coefficients ℚ (c i k)) =
        -C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * ∑ k, map_int_coefficients ℚ (c i k) * map_int_coefficients ℚ (f k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hX, hY, hci]
    linear_combination ((D : MvPolynomial ι ℚ) * map_int_coefficients ℚ (A i none) -
      ∑ j, map_int_coefficients ℚ (A i (some j)) * map_int_coefficients ℚ (P j)) * hE + map_int_coefficients ℚ (A i none) * hCD
  obtain ⟨N, y, hN, h_le_6503, h_mem_824, hy⟩ := h_loc_1647 (G (G (G g))) ι (Fin m) (κ ⊕ Fin m × Fin (G (G g))) M b h_loc_18716 hb h_exists_24
  have hle : ∀ t, t ≤ G (G (G (G g))) → t ≤ G' g := fun t ht => hL.le (i := 4) (b := g) ht (by norm_num)
  refine ⟨N, fun j => y (Sum.inl j), hN, hle N h_le_6503, fun j => effective_form_bound_mono (h_mem_824 _) (hle _ le_rfl), ?_⟩
  have hz : ∀ i, ∑ j : κ, aeval w (A i (some j)) * aeval w (y (Sum.inl j)) = (N : E.K) * aeval w (A i none) := by
    intro i
    have h := congrArg (aeval w) (congrFun hy i)
    have h0 : ∀ p : Fin m × Fin (G (G g)), aeval w (M i (Sum.inr p)) = 0 := by
      rintro ⟨i', k⟩
      simp only [M, Matrix.of_apply, Sum.elim_inr]
      split_ifs
      · exact RingHom.mem_ker.1 (hf k).1
      · exact map_zero _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_add, map_sum, map_mul, h0, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.smul_apply, nsmul_eq_mul] at h
    simpa [M, b] using h
  have h_loc_11548 : ∀ o : Option κ, (o.elim (-(N : E.K)) fun j => aeval w (y (Sum.inl j))) ∈ gen w := by
    rintro (_ | j)
    · exact neg_mem (natCast_mem _ N)
    · exact adjoin_root_elim_eq w _
  have hs := (hiff _ h_loc_11548).2 fun i => by
    simp only [Fintype.sum_option, Option.elim]
    rw [hz i]
    ring
  intro s
  have h := hs s
  simp only [Fintype.sum_option, Option.elim, v'] at h
  linear_combination (-1 : E.K) * h

end w_arith.number_field_absolute_value_condition_33
