import P.HomogeneousRelationOfDenseMultiples_M55648
import P.ComplexCoordinateConditionComp_M35590
import P.ExistsCountableCompatibleExtension_M62601
import P.ExistsLipschitzRemainder_M72744

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Height Module NumberField

def scaled_integral_degree_bound (g d n c s m : ℕ) : ℕ := d * (alternating_expansion_bound n * (m ^ 2 + (4 ^ g * d + d * (d * alternating_expansion_integral_degree_bound d) + d)) +
  s + (alternating_expansion_bound n * d + 1) * (d * (c + (g + 1) * (3 * d * alternating_expansion_integral_degree_bound d) + (g + 1))))

def polynomial_complexity_bound_of_double_sum (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N c d : ℕ) : ℕ :=
  let n := galois_matrix_bound g k N d
  scaled_integral_degree_bound g d n c (∑ t ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1)), C m t)
    (polynomial_order_bound g (2 * k) (galois_matrix_bound_2 e N d n))

private theorem height_bound_of_mul_le {S d u v w x m h η l : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u) (wed_100 : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hη : 0 ≤ η) (hl : 0 ≤ l)
    (key : (S * d + 1) * (h - d * (u + x * l)) ≤ S * (η * m + d * h + (v + d * l) + d) + w * (1 + l)) :
    h ≤ (S * (m + (v + d)) + w + (S * d + 1) * (d * (u + x))) * (η + 1 + l) := by
  have r : 0 ≤ (S * d + 1) * d := by positivity
  have : 0 ≤ S * (m * (1 + l) + v * (η + l) + d * η) + w * η + (S * d + 1) * d * (u * (η + l) + x * (η + 1)) := by
    positivity
  linarith

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c d : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem PeriodValueModel.period_frame_degree_bound (pow_dvd_of_mem_sup_span : NumberFieldPolynomials_2.degree_coefficient_bounds e C) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c) (N₀ : N ≠ 0)
    (even : Even N) (k₀ : k ≠ 0) (deg : finrank ℚ L ≤ d) (o : PeriodValueModel g N L) {Ω i} (h_mem_2487 : o.Ω = Ω) (hi : o.i = i)
    (D : ConjugateFrameSections K L Ω (2 * k) N) {a : V (Fin g)}
    (hp : ∀ (j : ℕ) (s : L ≃ₐ[K] L), is_etale_polynomial_presentation i (s ∘ o.y j) fun b => D.form s b (j • a))
    (dense : ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
      (∀ j : ℕ, Q.eval (D.trace i δ · (j • a)) = 0) → ∀ x, Q.eval (D.trace i δ · x) = 0) {η : ℝ}
    (finrank_span_aeval_le : o.period_value_model_condition η) :
    logHeight (o.y 0) ≤ polynomial_complexity_bound_of_double_sum e C g k N c d * (η + 1 + Real.log |(discr K : ℝ)|) := by
  classical
  subst h_mem_2487 hi
  obtain ⟨n, hn⟩ : ∃ n, n = galois_matrix_bound g k N d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = polynomial_order_bound g (2 * k) (galois_matrix_bound_2 e N d n) := ⟨_, rfl⟩
  have d₀ : 0 < finrank K L := finrank_pos
  have tower_1 := finrank_mul_finrank ℚ K L
  have d₁ : finrank K L ≤ d := (Nat.le_mul_of_pos_left _ finrank_pos).trans (tower_1.trans_le deg)
  have d₂ : finrank ℚ K ≤ d := (Nat.le_mul_of_pos_right _ d₀).trans (tower_1.trans_le deg)
  obtain ⟨δ, ω, frame⟩ := exists_bounded_trace_dual_system L
  have hF : alternating_expansion_integral_degree_bound (finrank ℚ L) ≤ alternating_expansion_integral_degree_bound d := by
    unfold alternating_expansion_integral_degree_bound
    gcongr
  have ne (j : ℕ) (s) : ∃ l, D.form s l (j • a) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := o.torsion_subgroup_reduction j
    obtain ⟨κ', infinite_place_bounds_1, h'⟩ := hp j s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (normalized_point_ne_zero o.exi_130 even N₀ (j • o.a))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinite_place_bounds_1 fun z => hl ((congrFun h l).trans
      (mul_eq_zero_of_right κ (by simpa using z))))⟩
  choose J blo_104 using ne 0
  have hE := D.weighted_frame_finset_product 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => blo_104 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.weighted_frame_polynomials_trace o.i δ
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[K] L) → FiniteRelationWitnesses (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_relation_witnesses, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, galois_matrix_bound, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) d₁)).trans le_self_add
  set h := logHeight (o.y 0) / finrank K L
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ : logHeight (o.y 0) ≤ d * h := by
    rw [← div_mul_cancel₀ (logHeight (o.y 0)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
    gcongr
  have h_loc_230 := finrank_span_aeval_le.nonneg_of_invariant_approximation
  have l₀ : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hl : Real.log |(discr K : ℝ)| = l at l₀
  have key := complex_coordinates_of_degree_bounds pow_dvd_of_mem_sup_span (o.i.comp (algebraMap K L)) (n := n) (r := alternating_expansion_bound n * d + 1)
    (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l => D.trace o.i δ l x) (fun x => augmented_derivative_matrix_2 (D.trace o.i δ) x)
    (Wei_100.coordinate_condition_of_period_support o.exi_130 theta hE E₀ hS) (fun j Q hQ z x => sum_pderiv_mul_augmented_eq_zero (fun l => (theta l).integral_of_derivation_valuation_bounds) hQ
      (Wei_100.homogeneous_eval_zero o.exi_130 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.exists_nonzero_augmented_determinant o.exi_130 frame N₀ even x.2)
    (fun f => (Wei_100.exists_homogeneous_vanishing_polynomial o.exi_130 theta (by positivity) (even_two_mul k) (by positivity) f).imp
      fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, galois_matrix_bound]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold polynomial_level_bound
      gcongr) (hn ▸ le_add_self) (t := fun j : Fin m => ⟨j.1 • a, ne j⟩) (fun j => D.trace_etale_presentation δ (hp j))
    (fun j hj Q hQ z x => dense _ δ Q j hQ (fun i => by
      rcases eq_or_ne j 0 with rfl | j₀
      · have e (x) : Q.eval x = Q.eval 0 := by simpa using (eval_smul_of_homogeneous_ternary hQ 0 x).symm
        exact (e _).trans ((e _).symm.trans (z ⟨0, hm ▸ Nat.succ_pos _⟩))
      have le : j * (finrank K L * N ^ 2) ≤ galois_matrix_bound_2 e N d n := Nat.mul_le_mul hj (Nat.mul_le_mul_right _ d₁)
      exact (Wei_100.eval_binary_form theta hQ).vanish_nsmul_of_initial_vanishing o.exi_130 (even_two_mul k) (by positivity)
        (by positivity) (fun i hi => z ⟨i, hm ▸ Nat.lt_succ_of_lt (hi.trans_le (by gcongr))⟩) i) x)
    (η := h - d * ((c + (g + 1) * (3 * d * alternating_expansion_integral_degree_bound d) : ℕ) + (g + 1 : ℕ) * l))
    (μ := η * (m ^ 2 : ℕ) + d * h + ((4 ^ g * d + d * (d * alternating_expansion_integral_degree_bound d) : ℕ) + d * l)) (by positivity)
    (fun j => by
      have h₂ := hl ▸ frame.log_height_le_discriminant (K := K) (o.y j)
      have h₃ : (finrank ℚ K : ℝ) * (l + (finrank ℚ L * alternating_expansion_integral_degree_bound (finrank ℚ L) : ℕ)) ≤
          d * (l + (d * alternating_expansion_integral_degree_bound d : ℕ)) := by gcongr
      have h₄ := finrank_span_aeval_le.log_height_orbit_le N₀ even deg j
      push_cast at h₂ h₃ ⊢
      linarith)
    fun j π hπ => by
      refine le_trans ?_ (hl ▸ D.etale_alternating_expansion o.exi_130 frame N₀ even local_exponent_sum_sub_correction (o.weight_zero_of_lifted_basis ▸ o.torsion_subgroup_reduction 0) (hp j) hπ)
      rw [Nat.cast_succ g]
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hl, Nat.cast_succ, Nat.cast_mul] at key
  rw [polynomial_complexity_bound_of_double_sum, ← hn, ← hm, scaled_integral_degree_bound, Nat.cast_mul d, mul_assoc]
  have sum := Nat.cast_le (α := ℝ).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun t => ∑ m ∈ Finset.range (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1)), C m t)
    (Finset.mem_range.2 (Nat.lt_succ_of_le d₂)))
  have := height_bound_of_mul_le (Nat.cast_nonneg _) d.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_230 l₀ (key.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.2 d₂) _) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right sum (by positivity))))
  refine h₁.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) d.cast_nonneg)
  push_cast
  ring

omit [NumberField K] [IsGalois K L] in
theorem PeriodValueModel.period_value_model_condition.period_value_height_bound {o : PeriodValueModel g N L} {η : ℝ} (k : o.period_value_model_condition η) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ (c + (1 + c) * elimination_height_bound g N d (1 + c * 2 + 4 ^ g * d) ^ 2 : ℕ) * η := by
  obtain ⟨j, hj, high⟩ := o.exists_period_value_height_gt g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  generalize elimination_height_bound g N d _ = m at hj
  have h_loc_230 := k.nonneg_of_invariant_approximation
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have := k.log_height_orbit_le N₀ hN hd ⟨j, hj⟩
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

end NumberFieldEmbeddings_1
