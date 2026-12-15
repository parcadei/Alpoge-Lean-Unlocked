module
public import P.EnergyGapLePerturbedNormSq_M83181
public import P.Value_M26443

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField AbcStatement_1 Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def polynomial_height_index (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem max_one_pos_1 (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem log_two_le_max_one (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem height_index_le_iff {x : F} {n : ℕ} : polynomial_height_index J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [polynomial_height_index, Nat.ceil_le, div_le_iff₀ (max_one_pos_1 J)]

theorem polynomial_height_index_mul_le (x y : F) : polynomial_height_index J (x * y) ≤ polynomial_height_index J x + polynomial_height_index J y := by
  rw [height_index_le_iff]
  have hx := (height_index_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (height_index_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [height_mul_le_2 x y]

theorem polynomial_height_index_add_le (x y : F) : polynomial_height_index J (x + y) ≤ polynomial_height_index J x + polynomial_height_index J y + 1 := by
  rw [height_index_le_iff]
  have hx := (height_index_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (height_index_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [ht_add_le x y, log_two_le_max_one J]

variable (F J) in
def field_weight_filtration : WeightedRingFiltration F where
  size := polynomial_height_index J
  size_zero := by simp [polynomial_height_index]
  size_one := by simp [polynomial_height_index]
  alg_of_size_neg x := by simp [polynomial_height_index]
  alg_of_size_mul_2 := polynomial_height_index_mul_le
  alg_of_size_add_1 := polynomial_height_index_add_le

theorem field_size_le_iff {x : F} {n : ℕ} : (field_weight_filtration F J).size x ≤ n ↔ ht x ≤ n * max 1 J := height_index_le_iff

@[simp] theorem filtration_size_inv (x : F) : (field_weight_filtration F J).size x⁻¹ = (field_weight_filtration F J).size x := by
  simp only [field_weight_filtration, polynomial_height_index, height_axioms_inv]

theorem size_div_le (x y : F) :
    (field_weight_filtration F J).size (x / y) ≤ (field_weight_filtration F J).size x + (field_weight_filtration F J).size y := by
  rw [div_eq_mul_inv]
  exact ((field_weight_filtration F J).alg_of_size_mul_2 x y⁻¹).trans (by rw [filtration_size_inv])

theorem size_inv_nat_cast_le (j : ℕ) : (field_weight_filtration F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, filtration_size_inv]
  exact (field_weight_filtration F J).size_nat_cast_le j

theorem size_nat_cast_le_of_log_le {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (field_weight_filtration F J).size (N : F) ≤ n := by
  rw [field_size_le_iff]
  exact (ht_nat_cast_le_log N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def section_degree (x : compatible_sections_subring F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem discriminant_error_absorption {x : compatible_sections_subring F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (max_one_pos_1 (H o)).le)

private theorem exists_section_degree_bound (x : compatible_sections_subring F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := compatible_sections_subring.valuation_base_change_of_order_one.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (max_one_pos_1 (H o)).le)⟩

theorem section_degree_le_iff {x : compatible_sections_subring F H} {n : ℕ} :
    section_degree x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => discriminant_error_absorption h (Nat.sInf_mem (exists_section_degree_bound x)), fun h => Nat.sInf_le h⟩

theorem section_degree_zero : section_degree (0 : compatible_sections_subring F H) = 0 :=
  Nat.le_zero.mp (section_degree_le_iff.mpr fun o => by simp)

theorem section_degree_one : section_degree (1 : compatible_sections_subring F H) = 0 :=
  Nat.le_zero.mp (section_degree_le_iff.mpr fun o => by simp)

theorem section_degree_neg (x : compatible_sections_subring F H) : section_degree (-x) = section_degree x := by
  refine le_antisymm (section_degree_le_iff.mpr fun o => ?_) (section_degree_le_iff.mpr fun o => ?_)
  · simpa using section_degree_le_iff.mp (le_refl (section_degree x)) o
  · simpa using section_degree_le_iff.mp (le_refl (section_degree (-x))) o

theorem section_degree_mul_le (x y : compatible_sections_subring F H) : section_degree (x * y) ≤ section_degree x + section_degree y := by
  refine section_degree_le_iff.mpr fun o => ?_
  have hx := section_degree_le_iff.mp (le_refl (section_degree x)) o
  have hy := section_degree_le_iff.mp (le_refl (section_degree y)) o
  have h := height_mul_le_2 (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((section_degree x + section_degree y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem section_degree_add_le (x y : compatible_sections_subring F H) : section_degree (x + y) ≤ section_degree x + section_degree y + 1 := by
  refine section_degree_le_iff.mpr fun o => ?_
  have hx := section_degree_le_iff.mp (le_refl (section_degree x)) o
  have hy := section_degree_le_iff.mp (le_refl (section_degree y)) o
  have h := ht_add_le (x.1 o) (y.1 o)
  have h2 := log_two_le_max_one (H o)
  show ht (x.1 o + y.1 o) ≤ ((section_degree x + section_degree y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def compatible_sections_filtration : WeightedRingFiltration (compatible_sections_subring F H) where
  size := section_degree
  size_zero := section_degree_zero
  size_one := section_degree_one
  alg_of_size_neg := section_degree_neg
  alg_of_size_mul_2 := section_degree_mul_le
  alg_of_size_add_1 := section_degree_add_le

namespace compatible_sections_filtration

theorem valuation_le_iff_inv_mul_mem_comap {x : compatible_sections_subring F H} {n : ℕ} :
    (compatible_sections_filtration F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := section_degree_le_iff

theorem section_size_le_iff {x : compatible_sections_subring F H} {n : ℕ} :
    (compatible_sections_filtration F H).size x ≤ n ↔ ∀ o, (field_weight_filtration (F o) (H o)).size (x.1 o) ≤ n := by
  rw [valuation_le_iff_inv_mul_mem_comap]
  exact forall_congr' fun o => field_size_le_iff.symm

private theorem nat_degree_le_of_map_le {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem section_eq_zero_of_values_zero {r : compatible_sections_subring F H} (hr : ∀ o, compatible_sections_subring.value_1 o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem polynomial_eq_zero_of_values {q : (compatible_sections_subring F H)[X]}
    (hq : ∀ o, q.map (compatible_sections_subring.value_1 o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine section_eq_zero_of_values_zero (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem section_polynomial_size_le_1 {p : (compatible_sections_subring F H)[X]}
    (hp : ∀ o, (field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.size (p.map (compatible_sections_subring.value_1 o)) ≤ G^[i] b) :
    (compatible_sections_filtration F H).map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (compatible_sections_subring.value_1 o)).natDegree ≤ G^[i] b := fun o =>
    (field_weight_filtration (F o) (H o)).minpoly_nat_degree_le_of_size hG (hp o)
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ G^[i] b :=
    nat_degree_le_of_map_le (S := F) (fun o => compatible_sections_subring.value_1 o) (fun r hr => section_eq_zero_of_values_zero hr) hp'
  refine (compatible_sections_filtration F H).size_le_of_degree_coeff_le hG (hG.up exists_weighted_homogeneous_monic_relation (Nat.le_succ i)) fun k => ?_
  refine section_size_le_iff.mpr fun o => ?_
  have h := (field_weight_filtration (F o) (H o)).exp_bound_of_scale_separation hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem section_form_size_le {p : (compatible_sections_subring F H)[X][Y]}
    (hp : ∀ o, (field_weight_filtration (F o) (H o)).energy_gap_le_perturbed_norm_sq.size (p.map (mapRingHom (compatible_sections_subring.value_1 o))) ≤ G^[i] b) :
    (compatible_sections_filtration F H).energy_gap_le_perturbed_norm_sq.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (compatible_sections_subring.value_1 o))).natDegree ≤ G^[i] b := fun o =>
    (field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG (hp o)
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ G^[i] b :=
    nat_degree_le_of_map_le (S := fun o => (F o)[X]) (fun o => mapRingHom (compatible_sections_subring.value_1 o))
      (fun q hq => polynomial_eq_zero_of_values hq) hp'
  refine (compatible_sections_filtration F H).map_pow_and_aeval_of_map_mul_right.size_le_of_degree_coeff_le hG (i := i + 3) (hG.up exists_weighted_homogeneous_monic_relation (by omega)) fun l => ?_
  refine section_polynomial_size_le_1 hG (i := i + 1) fun o => ?_
  have h := (field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem exists_common_pairing_cone (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (field_weight_filtration (F o) (H o)).energy_gap_le_perturbed_norm_sq.size (P o) ≤ G^[i] b) :
    ∃ p : (compatible_sections_subring F H)[X][Y], (∀ o, p.map (mapRingHom (compatible_sections_subring.value_1 o)) = P o) ∧
      (compatible_sections_filtration F H).energy_gap_le_perturbed_norm_sq.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ compatible_sections_subring F H := fun k j =>
    compatible_sections_subring.valuation_base_change_of_order_one.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      field_size_le_iff.mp ((field_weight_filtration (F o) (H o)).exp_bound_of_scale_separation hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := compatible_sections_subring.exists_polynomial_of_compatible_coefficients P (G^[i + 1] b)
    (fun o => hG.up ((field_weight_filtration (F o) (H o)).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG (hP o)) (Nat.le_succ i))
    (fun o j => (field_weight_filtration (F o) (H o)).minpoly_nat_degree_le_of_size hG (hc o j)) hmem
  exact ⟨Q, hQ, section_form_size_le hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end compatible_sections_filtration

end w_arith.scalar_extension_condition_1
