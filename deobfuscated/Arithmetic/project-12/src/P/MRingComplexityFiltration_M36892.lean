import P.NumberFieldCoordinateConditions_M85346

noncomputable section

namespace w_arith.BaseValGeom

open Classical w_arith.PolyValuations Polynomial IntermediateField Module

namespace local_section_axioms

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := eta_100 x + sum_109 x * s

lemma mk_ne_zero_1 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma lex_real_part_of_pair (a : ℝ) (n : ℤ) : eta_100 (mk a n) = a := by
  simp [eta_100, mk]

lemma mem_level_of_galois_compatibility (a : ℝ) (n : ℤ) : sum_109 (mk a n) = n := by
  simp [sum_109, mk]

lemma eq_lex_coordinates_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (eta_100 x) (sum_109 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [eta_100, sum_109, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma compatible_correspondences_mul (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma lex_le_iff_1 {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma mk_lt_mk_iff_1 {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma one_eq_mk_zero : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma val_131 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, compatible_correspondences_mul, lex_real_part_of_pair, lex_real_part_of_pair, lex_real_part_of_pair]

lemma mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, compatible_correspondences_mul, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]

lemma exponent_mul_eq_add {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, val_131 hx hy, mul_103 hx hy]; push_cast; ring

lemma exists_inverse_conjugate_lattice (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [compatible_correspondences_mul, one_eq_mk_zero]; simp

lemma eval_inv_1 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [eq_lex_coordinates_of_ne_zero hx, exists_inverse_conjugate_lattice]; simp only [E, lex_real_part_of_pair, mem_level_of_galois_compatibility]; push_cast; ring

lemma valuation_ratio_mono {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : sum_109 x = sum_109 y) : x ≤ y ↔ eta_100 x ≤ eta_100 y := by
  rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, lex_le_iff_1, lex_real_part_of_pair, lex_real_part_of_pair, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma lt_iff_log_lt_of_equal_order {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : sum_109 x = sum_109 y) : x < y ↔ eta_100 x < eta_100 y := by
  rw [← not_le, ← not_le, valuation_ratio_mono hy hx h.symm]

lemma eq_iff_log_eq_of_equal_order {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : sum_109 x = sum_109 y) : x = y ↔ eta_100 x = eta_100 y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, h, h']

lemma eventually_exponent_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, mk_lt_mk_iff_1] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (eta_100 y - eta_100 x) + ((sum_109 y : ℝ) - sum_109 x) * s)
        (nhds 0) (nhds ((eta_100 y - eta_100 x) + ((sum_109 y : ℝ) - sum_109 x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < eta_100 y - eta_100 x + ((sum_109 y : ℝ) - sum_109 x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((sum_109 x : ℝ) - sum_109 y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma val_102 {x : Γ} (hx : x ≠ 0) : eta_100 x⁻¹ = - eta_100 x := by
  rw [eq_lex_coordinates_of_ne_zero hx, exists_inverse_conjugate_lattice, lex_real_part_of_pair, lex_real_part_of_pair]

lemma sum_104 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = - sum_109 x := by
  rw [eq_lex_coordinates_of_ne_zero hx, exists_inverse_conjugate_lattice, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]

lemma sum_compl_coordinates_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => rw [pow_zero, one_eq_mk_zero, mem_level_of_galois_compatibility]; simp
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ eta_100 γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma valuation_of_nonzero_constant {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, lex_real_part_of_pair _ _⟩

lemma val_100 : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [one_eq_mk_zero, lex_real_part_of_pair]; simp⟩

lemma residue_congr_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [val_131 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma map_inv_of_mem {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [val_102 hx, e, norm_inv, Real.log_inv]⟩

lemma valuation_bound_of_curve_expansion {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact val_100
  | succ n ih => rw [pow_succ]; exact residue_congr_mul (pow_ne_zero _ hx) hx ih h1

lemma finite_valuation_estimate_1 (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma norm_prime_pos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma padic_prime_norm_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma exists_norm_between_and_one (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 norm_prime_pos, padic_prime_norm_lt_one⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_prime_pos (p := p)) hr
  have lie_103 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [padic_prime_norm_lt_one (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero lie_103)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [padic_prime_norm_lt_one (p := p)]

variable (p) in
def Mri_100 : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (Mri_100 p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := exists_norm_between_and_one (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma eventually_norm_between {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in Mri_100 p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma tendsto_log_ratio_and_nonneg : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (Mri_100 p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [eventually_norm_between (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma mem_eval_image_iff (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in Mri_100 p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, h_loc_2927⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (h_loc_2927 ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def inv_product_pos_and_le_inv_mul_pow (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def pro_100 (H : FermionicVacuumRelations D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (inv_product_pos_and_le_inv_mul_pow b c σ)

def padic_group_element (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma local_cover_small_range {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : SmallRangeSequence c 0 (inv_product_pos_and_le_inv_mul_pow b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [inv_product_pos_and_le_inv_mul_pow, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [inv_product_pos_and_le_inv_mul_pow, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [inv_product_pos_and_le_inv_mul_pow, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma log_norm_cover_eq_exponent {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖inv_product_pos_and_le_inv_mul_pow b c σ‖ = E (padic_group_element b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [inv_product_pos_and_le_inv_mul_pow, padic_group_element, Bool.false_eq_true, ite_false, norm_div, E, lex_real_part_of_pair, mem_level_of_galois_compatibility]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [inv_product_pos_and_le_inv_mul_pow, padic_group_element, E, lex_real_part_of_pair, mem_level_of_galois_compatibility]

lemma valuation_at_origin_eq_radius_value (H : FermionicVacuumRelations D z c) {ρ : PadicAlgCl p} (hA : SmallRangeSequence c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.pow_dvd_of_mem_sup_span 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma valuation_aeval_eq_sup (H : FermionicVacuumRelations D z c) {ρ : PadicAlgCl p} (hA : SmallRangeSequence c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_loc_17569 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.pow_dvd_of_mem_sup_span 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, valuation_at_origin_eq_radius_value H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def CompatibleValuedDerivations (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in Mri_100 p, eta_100 (pro_100 H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma exists_smaller_range_sequence : ∀ᶠ σ in Mri_100 p, SmallRangeSequence c 0 (inv_product_pos_and_le_inv_mul_pow b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [eventually_norm_between H.thin] with σ hσ
  exact ⟨local_cover_small_range hb hσ.1 hσ.2, hσ.1⟩

lemma projective_generator_ne_zero {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : pro_100 H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma fiber_order_zero (σ : PadicAlgCl p) (g : F) : sum_109 (pro_100 H b σ g) = 0 := H.real _ _ g

lemma eventually_fiber_lt {g h : F} {γ γ' : Γ} (hg : CompatibleValuedDerivations H b g γ) (hh : CompatibleValuedDerivations H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in Mri_100 p, pro_100 H b σ g < pro_100 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, tendsto_log_ratio_and_nonneg.eventually (eventually_exponent_lt hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [lt_iff_log_lt_of_equal_order (projective_generator_ne_zero H hg.1) (projective_generator_ne_zero H hh.1) (by rw [fiber_order_zero, fiber_order_zero]), h1, h2]
  exact h3

lemma eventually_local_values_equal {g h : F} {γ : Γ} (hg : CompatibleValuedDerivations H b g γ) (hh : CompatibleValuedDerivations H b h γ) :
    ∀ᶠ σ in Mri_100 p, pro_100 H b σ g = pro_100 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [eq_iff_log_eq_of_equal_order (projective_generator_ne_zero H hg.1) (projective_generator_ne_zero H hh.1) (by rw [fiber_order_zero, fiber_order_zero]), h1, h2]

lemma generator_bound_mono {g h : F} {γ γ' : Γ} (hg : CompatibleValuedDerivations H b g γ) (hh : CompatibleValuedDerivations H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in Mri_100 p, pro_100 H b σ g ≤ pro_100 H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (eventually_fiber_lt H hg hh hlt).mono fun _ h => h.le
  · exact (eventually_local_values_equal H hg hh).mono fun _ h => h.le

lemma compatible_value_unique {g : F} {γ γ' : Γ} (h1 : CompatibleValuedDerivations H b g γ) (h2 : CompatibleValuedDerivations H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (eventually_fiber_lt H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (eventually_fiber_lt H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma compatible_constant {t : PadicAlgCl p} (ht : t ≠ 0) :
    CompatibleValuedDerivations H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, mk_ne_zero_1 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [pro_100, H.norm, E, lex_real_part_of_pair, mem_level_of_galois_compatibility]; simp

include hb in
lemma compatible_parameter : CompatibleValuedDerivations H b z (padic_group_element b c) := by
  have key : ∀ᶠ σ in Mri_100 p, eta_100 (pro_100 H b σ z) = E (padic_group_element b c) (Real.log ‖σ‖) := by
    filter_upwards [exists_smaller_range_sequence H hb] with σ hσ
    simp only [pro_100]; rw [valuation_at_origin_eq_radius_value H hσ.1, H.norm, log_norm_cover_eq_exponent hb hσ.2]
  refine ⟨?_, by unfold padic_group_element; split <;> exact mk_ne_zero_1 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (exists_smaller_range_sequence H hb).exists
  have := valuation_at_origin_eq_radius_value H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma compatible_valued_derivations_mul {g h : F} {γ γ' : Γ} (hg : CompatibleValuedDerivations H b g γ) (hh : CompatibleValuedDerivations H b h γ') :
    CompatibleValuedDerivations H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, val_131 (projective_generator_ne_zero H hg.1) (projective_generator_ne_zero H hh.1), h1, h2, exponent_mul_eq_add hg.2.1 hh.2.1]

lemma compatible_value_inv {g : F} {γ : Γ} (hg : CompatibleValuedDerivations H b g γ) : CompatibleValuedDerivations H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, val_102 (projective_generator_ne_zero H hg.1), h1, eval_inv_1 hg.2.1]

lemma compatible_valued_derivations_one : CompatibleValuedDerivations H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, one_eq_mk_zero]; simp [E, lex_real_part_of_pair, mem_level_of_galois_compatibility]

lemma compatible_value_pow {g : F} {γ : Γ} (hg : CompatibleValuedDerivations H b g γ) (n : ℕ) : CompatibleValuedDerivations H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact compatible_valued_derivations_one H
  | succ n ih => simp only [pow_succ]; exact compatible_valued_derivations_mul H ih hg

lemma compatible_value_sup {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, CompatibleValuedDerivations H b (y n) (γ n))
    (hx : ∀ᶠ σ in Mri_100 p, pro_100 H b σ x = s.sup fun n => pro_100 H b σ (y n)) :
    CompatibleValuedDerivations H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have exi_115 : ∀ᶠ σ in Mri_100 p, ∀ n ∈ s, pro_100 H b σ (y n) ≤ pro_100 H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      generator_bound_mono H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in Mri_100 p, pro_100 H b σ x = pro_100 H b σ (y m) := by
    filter_upwards [hx, exi_115] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => pro_100 H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact projective_generator_ne_zero H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma center_valuation_condition (hb : b = false → c ≠ 0) : Val (p := p) (padic_group_element b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [padic_group_element, lex_real_part_of_pair]⟩
  · exact ⟨1, one_ne_zero, by simp [padic_group_element, lex_real_part_of_pair]⟩

lemma padic_group_element_ne_zero : padic_group_element b c ≠ 0 := by unfold padic_group_element; split <;> exact mk_ne_zero_1 _ _

def function_subring_on (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * padic_group_element b c ^ n

include hb in
lemma compatible_derivations_aeval {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : CompatibleValuedDerivations H b (aeval z P) (function_subring_on b c P) := by
  refine compatible_value_sup H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => compatible_valued_derivations_mul H (compatible_constant H (Polynomial.mem_support_iff.mp hn))
      (compatible_value_pow H (compatible_parameter H hb) n)) ?_
  filter_upwards [exists_smaller_range_sequence H hb] with σ hσ
  exact valuation_aeval_eq_sup H hσ.1 P

include hb in
lemma polynomial_valuation_condition_32 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (function_subring_on b c P) :=
  finite_valuation_estimate_1 _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    residue_congr_mul (mk_ne_zero_1 _ _) (pow_ne_zero _ padic_group_element_ne_zero)
      (valuation_of_nonzero_constant (Polynomial.mem_support_iff.mp hn)) (valuation_bound_of_curve_expansion padic_group_element_ne_zero (center_valuation_condition hb) n)

include hb in
lemma exists_compatible_value {g : F} (hg : g ≠ 0) : ∃ γ, CompatibleValuedDerivations H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_loc_2974, h_le_6533⟩ := (exists_smaller_range_sequence H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_6533.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_6533.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_arg_6372
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : CompatibleValuedDerivations H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [exists_smaller_range_sequence H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : pro_100 H b σ u = 1 := by
      simp only [pro_100]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', one_eq_mk_zero]; simp [E, lex_real_part_of_pair, mem_level_of_galois_compatibility]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [h_arg_6372]; field_simp
  refine ⟨1 * function_subring_on b c P * (function_subring_on b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact compatible_valued_derivations_mul H (compatible_valued_derivations_mul H hu (compatible_derivations_aeval H hb hP)) (compatible_value_inv H (compatible_derivations_aeval H hb hQ))
  · have hP0 := (compatible_derivations_aeval H hb hP).2.1
    have h_ne_zero_368 := (compatible_derivations_aeval H hb hQ).2.1
    exact residue_congr_mul (mul_ne_zero one_ne_zero hP0) (inv_ne_zero h_ne_zero_368)
      (residue_congr_mul one_ne_zero hP0 val_100 (polynomial_valuation_condition_32 hb hP)) (map_inv_of_mem h_ne_zero_368 (polynomial_valuation_condition_32 hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def wf_dvd_monoid_comap (g : F) : Γ := if h : ∃ γ, CompatibleValuedDerivations H b g γ then h.choose else 0

include hb in
lemma compatible_derivations_of_ne_zero {g : F} (hg : g ≠ 0) : CompatibleValuedDerivations H b g (wf_dvd_monoid_comap H b g) := by
  have h : ∃ γ, CompatibleValuedDerivations H b g γ := let ⟨γ, h, _⟩ := exists_compatible_value H hb hg; ⟨γ, h⟩
  simp only [wf_dvd_monoid_comap, h, dite_true]; exact h.choose_spec

lemma projective_residue_zero : wf_dvd_monoid_comap H b 0 = 0 := by
  have : ¬ ∃ γ, CompatibleValuedDerivations H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [wf_dvd_monoid_comap, this, dite_false]

include hb in
lemma compatible_value_eq {g : F} {γ : Γ} (h : CompatibleValuedDerivations H b g γ) : wf_dvd_monoid_comap H b g = γ :=
  compatible_value_unique H (compatible_derivations_of_ne_zero H hb h.1) h

include hb in
lemma comap_le_of_generator_bound_le {x y : F} (h : ∀ᶠ σ in Mri_100 p, pro_100 H b σ x ≤ pro_100 H b σ y) :
    wf_dvd_monoid_comap H b x ≤ wf_dvd_monoid_comap H b y := by
  by_cases hx : x = 0
  · rw [hx, projective_residue_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (projective_generator_ne_zero H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eventually_fiber_lt H (compatible_derivations_of_ne_zero H hb hy) (compatible_derivations_of_ne_zero H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma comap_lt_of_eventually_lt {x y : F} (h : ∀ᶠ σ in Mri_100 p, pro_100 H b σ x < pro_100 H b σ y) :
    wf_dvd_monoid_comap H b x < wf_dvd_monoid_comap H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, projective_residue_zero]; exact zero_lt_iff.mpr (compatible_derivations_of_ne_zero H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (generator_bound_mono H (compatible_derivations_of_ne_zero H hb hy) (compatible_derivations_of_ne_zero H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma generator_bound_le_of_comap_le {x y : F} (h : wf_dvd_monoid_comap H b x ≤ wf_dvd_monoid_comap H b y) :
    ∀ᶠ σ in Mri_100 p, pro_100 H b σ x ≤ pro_100 H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [projective_residue_zero, le_zero_iff] at h; exact absurd h (compatible_derivations_of_ne_zero H hb hx).2.1
  exact generator_bound_mono H (compatible_derivations_of_ne_zero H hb hx) (compatible_derivations_of_ne_zero H hb hy) h

variable (b) in
include hb in
def stable_under_fiber_extension : Valuation F Γ where
  toFun := wf_dvd_monoid_comap H b
  map_zero' := projective_residue_zero H
  map_one' := compatible_value_eq H hb (compatible_valued_derivations_one H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, projective_residue_zero]
    by_cases hh : h = 0
    · simp [hh, projective_residue_zero]
    exact compatible_value_eq H hb (compatible_valued_derivations_mul H (compatible_derivations_of_ne_zero H hb hg) (compatible_derivations_of_ne_zero H hb hh))
  map_add_le_max' g h := by
    rcases le_total (wf_dvd_monoid_comap H b g) (wf_dvd_monoid_comap H b h) with hgh | hgh
    · refine le_trans (comap_le_of_generator_bound_le H hb ?_) (le_max_right _ _)
      filter_upwards [generator_bound_le_of_comap_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (comap_le_of_generator_bound_le H hb ?_) (le_max_left _ _)
      filter_upwards [generator_bound_le_of_comap_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma fiber_extension_eq_comap (g : F) : stable_under_fiber_extension H b hb g = wf_dvd_monoid_comap H b g := rfl

lemma valuation_embedding_le_one {t : PadicAlgCl p} (ht : t ≠ 0) : stable_under_fiber_extension H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  compatible_value_eq H hb (compatible_constant H ht)

lemma fiber_extension_coordinate : stable_under_fiber_extension H b hb z = padic_group_element b c := compatible_value_eq H hb (compatible_parameter H hb)

lemma fiber_extension_monomial {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    stable_under_fiber_extension H b hb (aeval z P) = P.support.sup fun n => stable_under_fiber_extension H b hb (ι (P.coeff n)) * stable_under_fiber_extension H b hb z ^ n := by
  rw [fiber_extension_eq_comap, compatible_value_eq H hb (compatible_derivations_aeval H hb hP), function_subring_on]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [valuation_embedding_le_one H hb (Polynomial.mem_support_iff.mp hn), fiber_extension_coordinate]

lemma center_order_ne_zero : sum_109 (padic_group_element b c) ≠ 0 := by
  unfold padic_group_element; split <;> simp [mem_level_of_galois_compatibility]

lemma exists_rational_approximation_4 {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : stable_under_fiber_extension H b hb (aeval z P) ≤ stable_under_fiber_extension H b hb (aeval z Q)) :
    ∃ t, stable_under_fiber_extension H b hb (aeval z P - ι t * aeval z Q) < stable_under_fiber_extension H b hb (aeval z Q) := by
  set W := stable_under_fiber_extension H b hb with hW
  have h_loc_2956 : W (aeval z Q) ≠ 0 := by
    rw [hW, fiber_extension_eq_comap, compatible_value_eq H hb (compatible_derivations_aeval H hb hQ)]; exact (compatible_derivations_aeval H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, fiber_extension_coordinate]; exact padic_group_element_ne_zero
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have h_ne_zero_1135 : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, fiber_extension_monomial H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have integral_mul_shift_bound : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, fiber_extension_monomial H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have h_le_7731 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have one_sub_commutes_ad : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr h_le_7731))
  set t := P.coeff j / Q.coeff j with h_arg_6956
  have ht : W (ι t) ≤ 1 := by
    have h1 := integral_mul_shift_bound P j
    rw [heq, h_ne_zero_1135, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, h_arg_6956, div_mul_cancel₀ _ h_le_7731]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ one_sub_commutes_ad).mp h2
  set R := P - C t * Q with h_arg_11316
  have h_le_1608 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [h_arg_11316, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← h_le_1608]
  by_cases hlo_118 : R = 0
  · rw [hlo_118, map_zero, map_zero]; exact zero_lt_iff.mpr h_loc_2956
  have h_loc_5629 : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have h_loc_16179 : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [h_arg_11316, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [h_arg_11316, coeff_sub, coeff_C_mul, h_arg_6956, div_mul_cancel₀ _ h_le_7731, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ integral_mul_shift_bound P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (integral_mul_shift_bound Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [h_loc_16179]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have finite_criterion_of_specialization := congrArg sum_109 h
    rw [h_ne_zero_1135, mul_103 hc0 (pow_ne_zero _ hz), mul_103 one_sub_commutes_ad.ne' (pow_ne_zero _ hz),
      sum_compl_coordinates_pow hz, sum_compl_coordinates_pow hz, hW, valuation_embedding_le_one H hb hn', valuation_embedding_le_one H hb h_le_7731, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility,
      fiber_extension_coordinate] at finite_criterion_of_specialization
    have := center_order_ne_zero (b := b) (c := c)
    simp only [zero_add] at finite_criterion_of_specialization
    exact_mod_cast mul_right_cancel₀ this finite_criterion_of_specialization
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr hlo_118)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, fiber_extension_monomial H hb hlo_118, ← hW, e]
  exact h_loc_5629 m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma limit_le_of_eventually_le {x y : F} (h : ∀ᶠ σ in Mri_100 p, pro_100 H b σ x ≤ pro_100 H b σ y) :
    stable_under_fiber_extension H b hb x ≤ stable_under_fiber_extension H b hb y := comap_le_of_generator_bound_le H hb h

lemma specialized_value_le {x y : F} (h : stable_under_fiber_extension H b hb x ≤ stable_under_fiber_extension H b hb y) :
    ∀ᶠ σ in Mri_100 p, pro_100 H b σ x ≤ pro_100 H b σ y := generator_bound_le_of_comap_le H hb h

lemma exists_specialization_algebra (g : F) (hg1 : stable_under_fiber_extension H b hb g ≤ 1) : ∃ t, stable_under_fiber_extension H b hb (g - ι t) < 1 := by
  set W := stable_under_fiber_extension H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_loc_2974, h_le_6533⟩ := (exists_smaller_range_sequence H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_6533.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_6533.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_arg_6372
  have hu1 : W (u - 1) < 1 := by
    have := comap_lt_of_eventually_lt H hb (x := u - 1) (y := 1)
      (by filter_upwards [exists_smaller_range_sequence H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (compatible_value_eq H hb (compatible_valued_derivations_one H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [h_arg_6372]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have h_loc_2956 : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ h_loc_2956).mpr hPQ
    rwa [div_mul_cancel₀ _ h_loc_2956.ne', one_mul] at this
  obtain ⟨t, ht⟩ := exists_rational_approximation_4 H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ h_loc_2956, one_mul]; exact ht

end

end local_section_axioms


theorem local_section_axioms : LocalSectionAxioms := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨local_section_axioms.stable_under_fiber_extension H.toFermionicVacuumRelations b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := local_section_axioms.mem_eval_image_iff _
      ((local_section_axioms.compatible_derivations_of_ne_zero H.toFermionicVacuumRelations hb hg).2.2.and (local_section_axioms.exists_smaller_range_sequence H.toFermionicVacuumRelations hb))
    refine ⟨r, hr, fun ρ hA h_lt_894 => ?_⟩
    have h_le_4880 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have h_lt_505 : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr h_lt_505)).mpr h_le_4880
      · exact hA.2.2.1
    have e : local_section_axioms.inv_product_pos_and_le_inv_mul_pow b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [local_section_axioms.inv_product_pos_and_le_inv_mul_pow, div_div_cancel₀ (hb rfl)]
      · simp [local_section_axioms.inv_product_pos_and_le_inv_mul_pow]
    have h := (hP _ h_lt_894 hσ1).1
    simp only [local_section_axioms.pro_100, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in local_section_axioms.Mri_100 p,
        WeightedFiberEstimate p (local_section_axioms.pro_100 H.toFermionicVacuumRelations b σ) (H.δ 0) := by
      filter_upwards [local_section_axioms.exists_smaller_range_sequence H.toFermionicVacuumRelations hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (local_section_axioms.stable_under_fiber_extension H.toFermionicVacuumRelations b hb g) (local_section_axioms.stable_under_fiber_extension H.toFermionicVacuumRelations b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine local_section_axioms.limit_le_of_eventually_le H.toFermionicVacuumRelations hb ?_
        filter_upwards [hap, local_section_axioms.specialized_value_le H.toFermionicVacuumRelations hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine local_section_axioms.limit_le_of_eventually_le H.toFermionicVacuumRelations hb ?_
        filter_upwards [hap, local_section_axioms.specialized_value_le H.toFermionicVacuumRelations hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine local_section_axioms.limit_le_of_eventually_le H.toFermionicVacuumRelations hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine local_section_axioms.limit_le_of_eventually_le H.toFermionicVacuumRelations hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [eta_100]
    · obtain ⟨γ, hγ, t, ht, e⟩ := local_section_axioms.exists_compatible_value H.toFermionicVacuumRelations hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [local_section_axioms.fiber_extension_eq_comap, local_section_axioms.compatible_value_eq H.toFermionicVacuumRelations hb hγ, e]
  · exact fun g hg => local_section_axioms.exists_specialization_algebra H.toFermionicVacuumRelations hb g hg

end w_arith.BaseValGeom
