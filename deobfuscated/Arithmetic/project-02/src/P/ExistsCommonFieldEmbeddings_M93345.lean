import P.NormalizedLogHeightComp_M44166
import P.MatrixBoundOfSplitMap_M98138
import P.DerivationTransferOfUnitJacobian_M67743
import P.ExistsAdditiveBaseChange_M00067

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_phase_is_of_fin_order (q : ℚ) : IsOfFinOrder (complex_phase q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← phase_int_mul, ← complex_phase_even q.num,
      ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem finite_order_phase_of_pairing {a b : period_coordinate_space (Fin g)} (ha : admissible_period_coordinates a)
    (hb : admissible_period_coordinates b) (k : ℤ) :
    IsOfFinOrder (complex_phase (k * real_pairing a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := real_pairing_period_vectors l l'
  rw [← h₂, ← h₄, real_pairing_smul_left_1, real_pairing_smul_right_2] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * real_pairing a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have eventually_eq_of_equal_invariants : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert complex_phase_is_of_fin_order (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem theta_coefficient_translation (h : is_period_matrix Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g →
    ℤ) × (Fin g → ℤ)) (b : paired_residue_indices (Fin g) 2) :
    ∃ (u : ℂ) (r : paired_residue_indices (Fin g) M), IsOfFinOrder u ∧
      stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) (torsion_card_le_degree_pow M l) = u * theta_coefficient M Ω r := by
  obtain ⟨n, r, e⟩ := normalized_generic_point_eq_exp h M₀ hM l b
  refine ⟨_, r, ?_, (period_coordinate_eval_eq h _ b).symm.trans e⟩
  rw [← phase_int_mul]
  simpa using complex_phase_is_of_fin_order (n * (1 / M ^ (2 : ℕ)))

theorem theta_coefficient_eq_phase_mul_constant (h : is_period_matrix Ω) (c : paired_residue_indices (Fin g) 8) :
    theta_coefficient 8 Ω c = complex_phase (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * theta_constant Ω c := by
  have e := period_coordinate_eval_eq h 0 c
  simp only [stable_of_integral_pairing, real_pairing_zero_right, zero_add, Complex.ofReal_zero, mul_zero,
    complex_phase_zero, one_mul, exi_109, valuation_comparison_of_linear_forms, of_apply] at e
  simp only [theta_coefficient, ← e, period_coordinate_2, complex_phase, Option.elim, one_mul, ← tsum_mul_left, theta_constant]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [residue_period_coordinates, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [complexify_vector_1]; push_cast; ring

theorem theta_fourth_power_expansion (h : is_period_matrix Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : paired_residue_indices (Fin g) M) :
    ∃ (u : paired_residue_indices (Fin g) 2 → ℂ) (s : _ → paired_residue_indices (Fin g) M) (t : _ → paired_residue_indices (Fin g) 8),
      (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * theta_coefficient M Ω r ^ 4 = ∑ d, u d * (theta_coefficient M Ω (s d) * theta_constant Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : paired_residue_indices (Fin g) 2 → ℚ, ∀ a : Fin 4 → matrix_parameter_space (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i,
        theta_value_1 Ω (geometric_differential (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, complex_phase (c b + matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j) : ℚ) * ∏ i,
          theta_value_1 Ω (geometric_differential (a i + matrix_parameter_of_residues b)) :=
          (even_theta_relations h two_ne_zero).exists_shift_norm_prod_ge
  have e := hc ![matrix_parameter_of_residues r + matrix_parameter_of_residues r, 0, 0, 0]
  have mat_110 : ((2 : ℕ) : ℚ)⁻¹ • (matrix_parameter_of_residues r + matrix_parameter_of_residues r) = matrix_parameter_of_residues
    r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : theta_value_1 Ω (geometric_differential (-matrix_parameter_of_residues r)) = theta_value_1 Ω
    (geometric_differential (matrix_parameter_of_residues r)) := (even_theta_relations h two_ne_zero).even _
  have real {m : ℕ} (b : paired_residue_indices (Fin g) m) :
    geometric_differential (matrix_parameter_of_residues b) = residue_period_coordinates b := by
      ext <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]
  have sum (b : paired_residue_indices (Fin g) 2) :
    geometric_differential (matrix_parameter_of_residues r + matrix_parameter_of_residues r + matrix_parameter_of_residues b) = torsion_card_le_degree_pow M
    (integer_series_to_laurent r + integer_series_to_laurent r) + residue_period_coordinates b := by
    rw [torsion_card_le_degree_pow, period_lattice_vector_add, smul_add, ← residue_vector_eq_inv_smul_period]
    ext <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]
  have zero : torsion_card_le_degree_pow (ν := Fin g) 8 0 = 0 := by rw [torsion_card_le_degree_pow, period_lattice_vector_zero, smul_zero]
  choose u s hu k using theta_coefficient_translation h M₀ hM (integer_series_to_laurent r + integer_series_to_laurent r)
  choose u' t hu' k' using theta_coefficient_translation h (M := 8) (by decide) (by decide) 0
  simp only [zero, stable_of_integral_pairing, real_pairing_zero_right, zero_add, Complex.ofReal_zero, mul_zero,
    complex_phase_zero, one_mul,
    theta_coefficient_eq_phase_mul_constant h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, mat_110, add_sub_cancel_right,
    zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d =>
    ((complex_phase_is_of_fin_order (c d + matrix_parameter_pairing (matrix_parameter_of_residues d)
      (matrix_parameter_of_residues r + matrix_parameter_of_residues r))).mul
      ((finite_order_phase_of_pairing (residue_coordinates_admissible d)
    (b := torsion_card_le_degree_pow M (integer_series_to_laurent r + integer_series_to_laurent r)) ⟨M, _, M₀,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (complex_phase_is_of_fin_order (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)),
        ?_⟩
  rw [theta_coefficient, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : theta_value_1 Ω (torsion_card_le_degree_pow M (integer_series_to_laurent r + integer_series_to_laurent r) + residue_period_coordinates d) =
      complex_phase ((-1 : ℤ) * real_pairing (residue_period_coordinates d)
        (torsion_card_le_degree_pow M (integer_series_to_laurent r + integer_series_to_laurent r))) * (u d * theta_coefficient M Ω (s d)) := by
    rw [← k, stable_of_integral_pairing, ← mul_assoc, ← complex_phase_add]
    simp [complex_phase_zero]
  rw [this]
  ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.arithmetic_error_bound
namespace NumberFieldEmbeddings_1

open Height Module

variable {L L' K α β γ δ ε : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Field K]
    [NumberField K]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

theorem exi_120 (i : L →+* ℂ) (i' : L' →+* ℂ) {x : α → ℂ} (hx : ∀ a,
    IsAlgebraic ℚ (x a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ) (f : L →+* K) (f' : L' →+* K)
      (y : α → K),
      (∀ a, j (f a) = i a) ∧ (∀ a, j (f' a) = i' a) ∧ ∀ a, j (y a) = x a := by
  have := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finiteDimensional
  have := (AlgEquiv.ofInjectiveField i'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := ‹_›
  have : FiniteDimensional ℚ i'.toRatAlgHom.fieldRange := ‹_›
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range x)
    (Set.forall_mem_range.2 fun a => (hx a).isIntegral)
  let E := i.toRatAlgHom.fieldRange ⊔ i'.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ
    (Set.range x)
  exact ⟨E, inferInstance, .of_module_finite ℚ _, E.subtype,
    i.codRestrict E fun a => (le_sup_left.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    i'.codRestrict E fun a => (le_sup_right.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    fun a => ⟨x a, (le_sup_right : _ ≤ E) (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem exists_coordinate_valuation_bound [Nonempty δ] {x : α → K} {y : β → K} (hy : y ≠ 0)
    (h : ∀ (v : AbsoluteValue K ℝ) (D : ℝ), (∀ (u f : δ → K) (B : ℝ), (∀ d, IsOfFinOrder (u d)) →
      (∀ d, v (f d) ≤ B) →
      v (∑ d, u d * f d) ≤ D * B) → 0 ≤ D → ∀ a, ∃ b, v (x a) ≤ D * v (y b)) :
    logHeight x ≤ finrank ℚ K * Fintype.card δ + logHeight y := by
  have one (v : AbsoluteValue K ℝ) {u f : K} (hu : IsOfFinOrder u) : v (u * f) = v f := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
    rw [map_mul, (pow_eq_one_iff_of_nonneg (v.nonneg _) n₀.ne').1 (by
      rw [← map_pow, e, map_one]), one_mul]
  have up (v : AbsoluteValue K ℝ) (b) : v (y b) ≤ ⨆ b, v (y b) :=
    Finite.le_ciSup_of_le (f := fun b => v (y b)) b le_rfl
  refine (log_height_le_of_place_bounds hy (N := Fintype.card δ) (Nat.one_le_cast.2 Fintype.card_pos)
    (fun v a => ?_)
    fun v wed_100 a => ?_).trans (by gcongr; exact Real.log_le_self (by positivity))
  · obtain ⟨b, k⟩ := h v (Fintype.card δ) (fun u f B hu k => (v.sum_le _ _).trans (by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun d _ =>
        (one v (hu d)).trans_le (k d))) (by positivity) a
    exact k.trans (by gcongr; exact up v b)
  · obtain ⟨b, k⟩ := h v 1 (fun u f B hu k => Finset.sum_induction_nonempty _ (v · ≤ 1 * B)
      (fun s t a b => (wed_100 s t).trans (max_le a b)) Finset.univ_nonempty fun d _ =>
        (one v (hu d)).trans_le ((k d).trans_eq (one_mul _).symm)) zero_le_one a
    exact (k.trans_eq (one_mul _)).trans (up v b)

private theorem quartic_relation_bound [Nonempty δ] {θ : γ → K} {w : β →
    K} (hw : w ≠ 0) {m : K} (m₀ : m ≠ 0)
    {u : γ → δ → K} (hu : ∀ r d, IsOfFinOrder (u r d)) {s : γ → δ → γ} {t : γ → δ → β}
    (h : ∀ r, m * θ r ^ 4 = ∑ d, u r d * (θ (s r d) * w (t r d) ^ 3)) :
    logHeight θ ≤ finrank ℚ K * Fintype.card δ + logHeight w := by
  have := exists_coordinate_valuation_bound (δ := δ) (x := m • θ ^ 3) (y := w ^ 3) (fun e =>
    hw (pow_eq_zero_iff three_ne_zero |>.1 e))
    fun v D sum D₀ a => by
      have := Nonempty.intro a
      have := (Function.ne_iff.1 hw).nonempty
      obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
      obtain ⟨b, hb⟩ := Finite.exists_max fun b => v (w b)
      have k := sum (u r) (fun d => θ (s r d) * w (t r d) ^ 3) (v (θ r) * v (w b) ^ 3)
        (hu r) fun d => by
        rw [map_mul, map_pow]
        gcongr
        exacts [hr _, hb _]
      rw [← h, map_mul, map_pow] at k
      refine ⟨b, ?_⟩
      simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
      refine le_trans (b := v m * v (θ r) ^ 3) (by gcongr; exact hr a) ?_
      rcases (v.nonneg (θ r)).eq_or_lt with z | p
      · rw [← z, zero_pow three_ne_zero, mul_zero]
        positivity
      · exact le_of_mul_le_mul_left (by linarith) p
  rw [logHeight_smul_eq_logHeight _ m₀, logHeight_pow, logHeight_pow] at this
  push_cast at this
  linarith [show (0 : ℝ) ≤ finrank ℚ K * Fintype.card δ by positivity]

theorem log_height_sum_products_le [Nonempty ε] {θ : γ → K} (hθ : θ ≠ 0) {x : α → K} {n : ℕ} {u : α → ε →
    K}
    (hu : ∀ a d, IsOfFinOrder (u a d)) {s : α → ε → Fin n → γ} (h : ∀ a, x a = ∑ d, u a d * ∏ i,
      θ (s a d i)) :
    logHeight x ≤ finrank ℚ K * Fintype.card ε + n * logHeight θ := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.1 hθ
  rw [← logHeight_pow]
  refine exists_coordinate_valuation_bound (Function.ne_iff.2 ⟨r₀, pow_ne_zero n hr₀⟩) fun v D sum _ a => ?_
  have := Nonempty.intro r₀
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
  refine ⟨r, h a ▸ sum _ _ _ (hu a) fun d => ?_⟩
  rw [map_prod, Pi.pow_apply, map_pow]
  exact (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hr _).trans_eq (by simp)

theorem embedding_power_comparison [Nonempty δ] [Nonempty ε] (i : L →+* ℂ) (i' : L' →+* ℂ) {y : α →
    L} {w : β → L'}
    (hw : w ≠ 0) {θ : γ → ℂ} (hθ : θ ≠ 0) {m n : ℕ} (m₀ : m ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ r, ∃ (u : δ → ℂ) (s : δ → γ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧
      m * θ r ^ 4 = ∑ d, u d * (θ (s d) * i' (w (t d)) ^ 3))
    (h' : ∀ a, ∃ (u : ε → ℂ) (s : ε → Fin n → γ), (∀ d, IsOfFinOrder (u d)) ∧
      c * i (y a) = ∑ d, u d * ∏ k, θ (s d k)) :
    logHeight y / finrank ℚ L ≤ Fintype.card ε + n *
      (Fintype.card δ + logHeight w / finrank ℚ L') := by
  choose u s t hu h using h
  choose u' s' hu' h' using h'
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have m₁ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have alg := algebraic_of_fourth_power_relations (y := θ) fun r =>
    ⟨fun d => (m : ℂ)⁻¹ * (u r d * i' (w (t r d)) ^ 3), s r,
    fun d => (isAlgebraic_natCast m).inv.mul ((root (hu r d)).mul
      (((Algebra.IsAlgebraic.isAlgebraic _).algHom i'.toRatAlgHom).pow 3)), by
    rw [← inv_mul_cancel_left₀ m₁ (θ r ^ 4), h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring⟩
  obtain ⟨K, _, _, j, f, f', z, hf, hf', hz⟩ := exi_120 i i'
    (x := Sum.elim θ (Sum.elim (Function.uncurry u) (Function.uncurry u')))
    (by rintro (r | ⟨r, d⟩ | ⟨a, d⟩); exacts [alg r, root (hu r d), root (hu' a d)])
  have fin {a} (k : IsOfFinOrder (j a)) : IsOfFinOrder a :=
    (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 k
  have k₁ := quartic_relation_bound (θ := fun r => z (.inl r)) (w := fun b => f' (w b)) (m := m)
    (fun e => hw (funext fun b => (map_eq_zero f').1 (congrFun e b))) (Nat.cast_ne_zero.2 m₀)
    (u := fun r d => z (.inr (.inl (r, d)))) (fun r d => fin (hz _ ▸ hu r d)) (s := s) (t := t)
    fun r => j.injective (by simpa [hz, hf'] using h r)
  have k₂ := log_height_sum_products_le (θ := fun r => z (.inl r))
    (fun e => hθ (funext fun r =>
      (hz (.inl r)).symm.trans ((congrArg j (congrFun e r)).trans (map_zero j))))
    (u := fun a d => z (.inr (.inr (a, d)))) (fun a d => fin (hz _ ▸ hu' a d)) (s := s') fun _ =>
      rfl
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← normalized_log_height_comp f, ← normalized_log_height_comp f', div_le_iff₀ d₀, add_mul,
    mul_assoc, add_mul, div_mul_cancel₀ _ d₀.ne']
  refine le_trans (le_of_eq_of_le ?_ k₂) (by
    nlinarith [mul_le_mul_of_nonneg_left k₁ (Nat.cast_nonneg n)])
  rcases eq_or_ne y 0 with rfl | hy
  · exact congrArg _ (funext fun a => j.injective (by simpa [hz] using h' a))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
  obtain ⟨c, rfl⟩ : ∃ b, j b = c :=
    ⟨(∑ d, z (.inr (.inr (a, d))) * ∏ k, z (.inl (s' a d k))) / f (y a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h']
    simp [hz]⟩
  rw [← logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀)]
  exact congrArg _ (funext fun a => j.injective (by simpa [hz, hf] using h' a))

end NumberFieldEmbeddings_1

end
