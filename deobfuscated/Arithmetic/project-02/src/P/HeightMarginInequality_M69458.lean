import P.WeightedNormMulLe_M21367

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One.FinitePlaceBounds
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

private theorem cast_sub_le_cast_tsub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast le_tsub_add

private theorem weighted_bound_le_cross_ratio {r : ℕ} (f : AdmissiblePolynomialFamily r) (s l m : ℕ) :
    (cross_ratios_in_subfield m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + (m + 1)) ≤ f.local_exponent_sum_sub_correction s l m ∧
      (f.local_exponent_sum_sub_correction s l m : ℝ) ≤ cross_ratios_in_subfield m * (f.e * l) := by
  constructor
  · have h₁ := cast_sub_le_cast_tsub (cross_ratios_in_subfield m * ((f.e - 1) * l - s * f.e)) (f.e + m + 1)
    have h₂ := cast_sub_le_cast_tsub ((f.e - 1) * l) (s * f.e)
    have h₃ := mul_le_mul_of_nonneg_right (cast_sub_le_cast_tsub f.e 1) (Nat.cast_nonneg (α := ℝ) l)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h₁
    rw [Nat.cast_mul, Nat.cast_mul] at h₂
    rw [Nat.cast_one] at h₃
    have h₄ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₃ ((s : ℝ) * f.e)).trans h₂) (Nat.cast_nonneg (α := ℝ) (cross_ratios_in_subfield m))
    unfold AdmissiblePolynomialFamily.local_exponent_sum_sub_correction
    linarith
  · exact_mod_cast (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))

private theorem one_le_exponent {r : ℕ} (hr : 1 ≤ r) (f : AdmissiblePolynomialFamily r) : 1 ≤ f.e := by
  obtain ⟨j, _ | i⟩ := f
  · exact hr
  · exact Nat.le_add_left _ _

private theorem genus_bound_of_square_le {T r l n o y g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 0 ≤ l) (hl : l ≤ 83 * r)
    (hy : 0 ≤ y) (h₁ : r * y ≤ o) (h₂ : o ≤ r * y + r) (h₃ : r ^ 2 ≤ o) (hg : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) :
    T * (l - 228) * o ≤ g * y := by
  have hyo : y ≤ o := by nlinarith
  have a₁ : l * o ≤ l * (r * y) + 83 * o := by nlinarith [mul_le_mul_of_nonneg_left h₂ hl₀]
  have a₂ : l * y ≤ 83 * o := by nlinarith [mul_le_mul_of_nonneg_right hl hy]
  have a₃ : (r + n) * y ≤ T * o := by nlinarith [mul_le_mul_of_nonneg_left hyo hn, mul_le_mul_of_nonneg_right hT (hy.trans hyo)]
  have a₄ : T * ((l - 227) * o) ≤ T * (((r - 1) * l - 61 * r) * y) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hg hy]

private theorem genus_bound_of_order_le {T l n o g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (ho : 1 ≤ o)
    (hg : T * ((o - 1) * l - 61 * o) - (o + n) ≤ g) : T * (l - 228) * o - T * l ≤ g := by
  have a₁ := mul_le_mul_of_nonneg_right hT (zero_le_one.trans ho)
  have a₂ := mul_le_mul_of_nonneg_left ho hn
  linarith

private theorem genus_bound_of_two_sided {T r l n g x C : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 228 ≤ l)
    (hl : l ≤ 83 * r) (hx : 0 ≤ x) (hC : 0 ≤ C) (lo : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) (hi : g ≤ T * (r * l)) :
    T * (l - 228) * x - 2 * r * C ≤ g * x / r - 2 * r * C ∧ |g * x / r - 2 * r * C| ≤ T * l * x + 2 * r * C := by
  have r₀ : 0 < r := by linarith
  have T₀ : 0 ≤ T := by linarith
  have a₁ : T * (l - 228) * x ≤ g * x / r := by
    rw [le_div_iff₀ r₀, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hx
    linarith [mul_le_mul_of_nonneg_right hT r₀.le, mul_le_mul_of_nonneg_left hl T₀, mul_le_mul_of_nonneg_left hr hn]
  have a₂ : g * x / r ≤ T * l * x := by
    rw [div_le_iff₀ r₀, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have a₃ : 0 ≤ T * (l - 228) * x := mul_nonneg (mul_nonneg T₀ (by linarith)) hx
  have a₄ : 0 ≤ r * C := by positivity
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem auxiliary_index_card_le {T r l n C k θ : ℝ} (hT : 0 ≤ T) (hr : 1 ≤ r) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hC : C = T * (n * (2 * (l + 61)))) (hk : 20 * r ^ 2 * C ≤ k) (hθ : 1 ≤ θ) : T * l * (3 * θ) + 2 * r * C ≤ k * θ := by
  have c₁ : T * l ≤ C := hC ▸ mul_le_mul_of_nonneg_left (by nlinarith) hT
  have c₀ : 0 ≤ C := (mul_nonneg hT hl).trans c₁
  have c₂ := mul_le_mul_of_nonneg_right (show 3 + 2 * r ≤ 20 * r ^ 2 by nlinarith) c₀
  linarith [mul_le_mul_of_nonneg_right (c₂.trans hk) (zero_le_one.trans hθ),
    mul_le_mul_of_nonneg_right c₁ (zero_le_one.trans hθ), mul_le_mul_of_nonneg_left hθ (show 0 ≤ r * C by positivity)]

private theorem height_margin_inequality {u r l n h ν N L : ℝ} (hu : 1 ≤ u) (hr : r = 18 * u) (hl : l = 1488 * u) (hn : 0 ≤ n)
    (hL : 4 * L ≤ ν) (hν : r ≤ ν) (size : r * (r ^ 2 + n) * ν ≤ h) (hN : N ≤ (1 - 1 / u) * h) :
    (2 * (l + 61) + 1) * (h + ν) ≤
      (l - 228) * (3 * h - 20) - l * N - (n * (2 * (l + 61)) + l * r ^ 2) * L - 2 * r * (n * (2 * (l + 61))) := by
  have r₀ : 18 ≤ r := by linarith
  have finset_spec : 0 ≤ ν := by linarith
  have l₁ : l + 61 ≤ 87 * r := by linarith
  have b₀ : 0 ≤ r * n * ν := by positivity
  have b₁ : 0 ≤ r ^ 3 * ν := by positivity
  have b₂ : r ^ 3 * ν + r * n * ν ≤ h := by linarith
  have a₁ : l * N ≤ (l - 1488) * h := by
    have : l * ((1 - 1 / u) * h) = (l - 1488) * h := by
      rw [hl]
      field_simp
    exact (mul_le_mul_of_nonneg_left hN (by linarith)).trans this.le
  have a₂ : (n * (2 * (l + 61)) + l * r ^ 2) * L ≤ 44 * h := by
    have c₁ : n * (2 * (l + 61)) + l * r ^ 2 ≤ 174 * (r * n) + 87 * r ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left l₁ hn, mul_le_mul_of_nonneg_right (show l ≤ 87 * r by linarith) (sq_nonneg r)]
    have c₀ : 0 ≤ n * (2 * (l + 61)) + l * r ^ 2 := by
      have : 0 ≤ l := by linarith
      positivity
    have c₂ := mul_le_mul_of_nonneg_left (show L ≤ ν / 4 by linarith) c₀
    have c₃ := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ ν / 4 by linarith)
    linarith
  have a₃ : 2 * r * (n * (2 * (l + 61))) ≤ 348 * h := by
    have c₁ := mul_le_mul_of_nonneg_left (show l + 61 ≤ 87 * ν by linarith) (show 0 ≤ r * n by positivity)
    linarith
  have a₄ : 324 * (r * ν) ≤ h := by
    have c₁ := mul_le_mul_of_nonneg_right (show 324 ≤ r ^ 2 by nlinarith) (show 0 ≤ r * ν by positivity)
    linarith
  have a₅ : (2 * (l + 61) + 1) * ν ≤ 175 * (r * ν) := by
    have c₁ := mul_le_mul_of_nonneg_right (show 2 * (l + 61) + 1 ≤ 175 * r by linarith) finset_spec
    linarith
  have a₆ : 18 * r ≤ r * ν := by nlinarith
  linarith

theorem relation_weight_le_number_field_bound (t : ℕ) (F : Type) [Field F] [NumberField F] : (relation_term_weight t : ℝ) ≤ number_field_bound_1 (order t) F := by
  have h₁ : relation_term_weight t ≤ order t := by
    have := Nat.lt_pow_self (n := (tuple_height t + add_four 3 + 1) / 2) (show 1 < 4 by norm_num)
    have hl : tuple_height t = 1488 * (t + 1) := by
      show 6 * (t + 1) * (3 + 1) * (61 + 1) = _
      ring
    unfold order pow_four_half_size_sub_one relation_term_weight marked_ideal_order
    omega
  have h₂ : (relation_term_weight t : ℝ) ≤ (order t : ℝ) ^ 3 := by exact_mod_cast h₁.trans (Nat.le_self_pow three_ne_zero _)
  have h₃ : 0 ≤ log_discriminant F := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
  have h₄ := Real.log_natCast_nonneg (finrank ℚ F)
  have h₅ : (0 : ℝ) ≤ (order t : ℝ) ^ 3 := by positivity
  have h₆ : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F := by nlinarith
  unfold number_field_bound_1
  nlinarith [mul_le_mul_of_nonneg_left h₆ h₅]

theorem weighted_multiplicity_bound {P Q : Type} [Fintype Q] (t : ℕ) {S₀ S : Finset P} (sub : S ⊆ S₀) (o δ y : P → ℕ)
    (cls : P → AdmissiblePolynomialFamily (relation_term_weight t)) (μ : P → ℝ) (j : Q → Fin 3) (mult h_loc_13078 : Q → ℝ) {d h ν N L : ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (h_loc_2456 : ∀ v, 0 ≤ mult v) (hd : ∑ v, mult v = d) (h_exists_126 : ∀ v, 0 ≤ h_loc_13078 v)
    (local_derivation_defect_le : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = relation_term_weight t ∧ y v = o v / relation_term_weight t ∧ relation_term_weight t ^ 2 ≤ o v)
    (dropped : ∀ v ∈ S₀, v ∉ S → o v ≤ relation_term_weight t ^ 2 * δ v)
    (lower : d * (3 * h - 20) ≤ ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_loc_13078 v)
    (upper : ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_loc_13078 v ≤ d * (3 * (h + ν)))
    (inv_product_pos_and_le_inv_mul_pow : ∑ v ∈ S₀, μ v ≤ d * N) (abs_val_form_le : ∑ v ∈ S₀, δ v * μ v ≤ d * L) (hL : 4 * L ≤ ν) (hν : (relation_term_weight t : ℝ) ≤ ν)
    (size : tangent_minor_cross_identity t * ν ≤ h) (hN : N ≤ (1 - 1 / (t + 1)) * h) :
    let g : AdmissiblePolynomialFamily (relation_term_weight t) → ℕ := fun f => f.local_exponent_sum_sub_correction (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t))
    let C : ℕ := arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t))
    let V : Q → ℝ := fun v => g (j v, none) * h_loc_13078 v / relation_term_weight t - 2 * relation_term_weight t * C
    ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v + ∑ v, mult v * |V v| ≤ d * ((residue_degree_eq_finrank_of_surjective t : ℝ) ^ 3 * (h + ν)) ∧
      d * (((polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) : ℕ) + 4) * (h + ν)) ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - (C * δ v : ℕ)) * μ v + ∑ v, mult v * V v := by
  classical
  intro g C V
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t + 1 := ⟨_, rfl⟩
  have u₁ : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg t)
  have r₁ : 1 ≤ relation_term_weight t := by unfold relation_term_weight marked_ideal_order; omega
  have hr : (relation_term_weight t : ℝ) = 18 * u := by rw [hu, relation_term_weight, marked_ideal_order]; push_cast; ring
  have hl : (tuple_height t : ℝ) = 1488 * u := by
    rw [hu, show tuple_height t = 6 * (t + 1) * (3 + 1) * (61 + 1) from rfl]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (pow_four_half_size_sub_one 3 (tuple_height t) : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = cross_ratios_in_subfield (pow_four_half_size_sub_one 3 (tuple_height t)) := ⟨_, rfl⟩
  have n₁ : 1 ≤ n := hn ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h_loc_25240 : T = 8 * n ^ 2 := by rw [hT, hn, cross_ratios_in_subfield]; push_cast; ring
  have T₁ : n + 1 ≤ T := by nlinarith
  have h_le_4594 : 4 ≤ T := by nlinarith
  have hs : ((polynomial_size_bound_add_three 3 : ℕ) : ℝ) = 61 := by rw [show polynomial_size_bound_add_three 3 = 61 from rfl]; norm_num
  have hD : ((polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) : ℕ) : ℝ) = T * (2 * (tuple_height t + 61)) := by
    rw [polynomial_index_count, hT, ← hs]; push_cast; ring
  have hC : (C : ℝ) = T * (n * (2 * (tuple_height t + 61))) := by
    rw [show C = (pow_four_half_size_sub_one 3 (tuple_height t) + 1) * polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) from rfl,
      Nat.cast_mul, hD, hn]
    push_cast; ring
  have hk : 20 * (relation_term_weight t : ℝ) ^ 2 * C ≤ residue_degree_eq_finrank_of_surjective t := by exact_mod_cast Nat.le_add_right _ _
  have h_loc_12721 : (tangent_minor_cross_identity t : ℝ) = relation_term_weight t * (relation_term_weight t ^ 2 + n) := by rw [tangent_minor_cross_identity, order, hn]; push_cast; ring
  have hg : ∀ f, T * (((f.e : ℝ) - 1) * tuple_height t - 61 * f.e) - (f.e + n) ≤ g f ∧ (g f : ℝ) ≤ T * (f.e * tuple_height t) :=
    fun f => by rw [hT, hn, ← hs]; exact weighted_bound_le_cross_ratio f _ _ _
  have hg' : ∀ v, T * (((relation_term_weight t : ℝ) - 1) * tuple_height t - 61 * relation_term_weight t) - (relation_term_weight t + n) ≤ g (j v, none) ∧
      (g (j v, none) : ℝ) ≤ T * (relation_term_weight t * tuple_height t) := fun v => hg (j v, none)
  have hV : ∀ v, V v = g (j v, none) * h_loc_13078 v / relation_term_weight t - 2 * relation_term_weight t * C := fun _ => rfl
  have fin : ∀ v ∈ S, T * (tuple_height t - 228) * o v - T * tuple_height t ≤ ((g (cls v) * y v : ℕ) : ℝ) ∧
      ((g (cls v) * y v : ℕ) : ℝ) ≤ T * tuple_height t * o v := fun v wed_100 => by
    obtain ⟨lo, hi⟩ := hg (cls v)
    have l₀ : (0 : ℝ) ≤ T * tuple_height t := by positivity
    rw [Nat.cast_mul]
    rcases local_derivation_defect_le v wed_100 with ⟨he, hy⟩ | ⟨he, hy, ho⟩
    · have o₁ : (1 : ℝ) ≤ o v := by exact_mod_cast he ▸ one_le_exponent r₁ (cls v)
      rw [he] at lo hi
      rw [hy, Nat.cast_one, mul_one]
      exact ⟨genus_bound_of_order_le (zero_le_one.trans n₁) T₁ o₁ lo, by linarith⟩
    · rw [he] at lo hi
      have a₁ : (relation_term_weight t : ℝ) * y v ≤ o v := by exact_mod_cast hy ▸ Nat.mul_div_le _ _
      have a₂ : (o v : ℝ) ≤ relation_term_weight t * y v + relation_term_weight t := by
        exact_mod_cast hy ▸ (Nat.lt_mul_div_succ (o v) r₁).le.trans (Nat.mul_succ _ _).le
      have a₃ := genus_bound_of_square_le (by linarith) T₁ (by linarith) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) a₁ a₂
        (by exact_mod_cast ho) lo
      have a₄ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (y v))
      have a₅ := mul_le_mul_of_nonneg_left a₁ l₀
      exact ⟨by linarith, by linarith⟩
  have drop : ∀ v ∈ S₀, v ∉ S → (o v : ℝ) ≤ relation_term_weight t ^ 2 * δ v := fun v wed_100 hv' => by exact_mod_cast dropped v wed_100 hv'
  rw [hD]
  rw [h_loc_12721] at size
  rw [← hu] at hN
  simp only [Nat.cast_mul C]
  clear_value V C g
  generalize (relation_term_weight t : ℝ) = r at hr hk hg' hV drop hν size
  generalize (tuple_height t : ℝ) = l at hl hC hg' fin ⊢
  have r₀ : 0 < r := by linarith
  have l₀ : 228 ≤ l := by linarith
  have d₀ : 0 ≤ d := hd ▸ Finset.sum_nonneg fun v _ => h_loc_2456 v
  have C₀ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have LocalModelCompatibility : 0 ≤ T * l := by positivity
  have inf : ∀ v, T * (l - 228) * h_loc_13078 v - 2 * r * C ≤ V v ∧ |V v| ≤ T * l * h_loc_13078 v + 2 * r * C := fun v =>
    hV v ▸ genus_bound_of_two_sided (zero_le_one.trans n₁) T₁ (by linarith) l₀ (by linarith) (h_exists_126 v) C₀ (hg' v).1 (hg' v).2
  have finset_spec : 0 ≤ ν := r₀.le.trans hν
  have h₀ : 0 ≤ h := le_trans (by positivity) size
  clear hg hg' hV hD h_loc_12721 h_loc_25240 hT hn hs hu
  constructor
  · have s₁ : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v ≤ T * l * ∑ v ∈ S₀, o v * μ v := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun v wed_100 => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
        mul_nonneg LocalModelCompatibility (mul_nonneg (Nat.cast_nonneg _) (hμ v)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fin v wed_100).2 (hμ v)
    have s₂ : ∑ v, mult v * |V v| ≤ T * l * ∑ v, mult v * h_loc_13078 v + 2 * r * C * d := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).2 (h_loc_2456 v)]
    have s₃ := mul_le_mul_of_nonneg_left upper LocalModelCompatibility
    have c₁ : (residue_degree_eq_finrank_of_surjective t : ℝ) ≤ (residue_degree_eq_finrank_of_surjective t : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero _
    have c₂ := auxiliary_index_card_le (θ := h + ν) (by linarith) (by linarith) (by linarith) n₁ hC (hk.trans c₁) (by linarith)
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]
  · have α₀ : 0 ≤ T * (l - 228) := mul_nonneg (by linarith) (by linarith)
    have β₀ : 0 ≤ C + T * l * r ^ 2 := by positivity
    have s₁ : T * (l - 228) * ∑ v ∈ S₀, o v * μ v - T * l * ∑ v ∈ S₀, μ v - (C + T * l * r ^ 2) * ∑ v ∈ S₀, δ v * μ v ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - C * δ v) * μ v := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sdiff sub]
      refine (add_le_add (Finset.sum_nonpos fun v wed_100 => ?_) (Finset.sum_le_sum fun v wed_100 => ?_)).trans (zero_add _).le
      · obtain ⟨wed_100, hv'⟩ := Finset.mem_sdiff.1 wed_100
        have a₁ := mul_le_mul_of_nonneg_left (drop v wed_100 hv') LocalModelCompatibility
        have a₂ : 0 ≤ T * o v := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have a₃ : (0 : ℝ) ≤ C * δ v := by positivity
        have a₄ : T * (l - 228) * o v - T * l - (C + T * l * r ^ 2) * δ v ≤ 0 := by linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg a₄ (hμ v)]
      · have a₁ : 0 ≤ T * l * r ^ 2 * δ v * μ v := mul_nonneg (by positivity) (hμ v)
        linarith [mul_le_mul_of_nonneg_right (fin v wed_100).1 (hμ v)]
    have s₂ : T * (l - 228) * ∑ v, mult v * h_loc_13078 v - 2 * r * C * d ≤ ∑ v, mult v * V v := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).1 (h_loc_2456 v)]
    have s₃ := mul_le_mul_of_nonneg_left lower α₀
    have s₄ := mul_le_mul_of_nonneg_left inv_product_pos_and_le_inv_mul_pow LocalModelCompatibility
    have s₅ := mul_le_mul_of_nonneg_left abs_val_form_le β₀
    have c₁ := mul_le_mul_of_nonneg_left (height_margin_inequality u₁ hr hl (by linarith) hL hν size hN) (show 0 ≤ T by linarith)
    have c₂ : (T * (2 * (l + 61)) + 4) * (h + ν) ≤
        T * (l - 228) * (3 * h - 20) - T * l * N - (C + T * l * r ^ 2) * L - 2 * r * C := by
      rw [hC]
      linarith [mul_le_mul_of_nonneg_right h_le_4594 (show 0 ≤ h + ν by linarith)]
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]

end w_arith.Flat.One.FinitePlaceBounds
