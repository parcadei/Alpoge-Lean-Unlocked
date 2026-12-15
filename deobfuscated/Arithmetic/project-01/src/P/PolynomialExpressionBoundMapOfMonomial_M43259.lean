import P.AffineRelationSystem_M41489
import P.HeightRatioLe_M35066
set_option autoImplicit false

attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

namespace ValuedPolynomialAlgebra.PolynomialCoordinates_7
end ValuedPolynomialAlgebra.PolynomialCoordinates_7
namespace AlgebraicCoordinates.PolynomialCoordinates_7
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.PolynomialCoordinates_7
variable [lie_coordinate_transform]
open MvPolynomial Height Matrix
open E291425 (base_field)
noncomputable section

theorem polynomial_expression_bound_map_of_monomials : AlgebraicCoordinates.M.intermediate_field_elimination_condition_1 := by
  intro α ι V _ _ _ v φ u U hU wed_100 hu hφ
  classical
  have h_loc_10578 : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace matrix_index_space base_field
  let cone_coordinate_coefficient : Module.Basis.ofVectorSpaceIndex matrix_index_space base_field → ι → matrix_index_space := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have h_mem_1416 : u = ∑ j ∈ s, b j • (fun l => ((cone_coordinate_coefficient j l : matrix_index_space) : base_field)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul matrix_index_space (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (uniform_points_of_coefficient_bounds _ _).trans (mul_comm _ _)
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((cone_coordinate_coefficient j l : matrix_index_space) : base_field)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [h_mem_1416, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, cone_coordinate_coefficient j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : matrix_index_space) : base_field) = v a l • u l by rw [uniform_points_of_coefficient_bounds, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [cone_coordinate_coefficient]
    ring
  have hws : ∀ l, u l = 0 → cone_coordinate_coefficient j l = 0 := fun l hl => by
    simp only [cone_coordinate_coefficient, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → matrix_index_space, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule matrix_index_space (ι → base_field) := (LinearMap.ker φ).restrictScalars matrix_index_space
  let E : ({l // u l ≠ 0} → matrix_index_space) →ₗ[matrix_index_space] (ι → base_field) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : matrix_index_space) : base_field) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, uniform_points_of_coefficient_bounds] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → matrix_index_space := fun a l => v a l.1
  have hR : ∀ a, AlgebraicCoordinates_1.lie_hom_of_commutator (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    refine (div_le_div_of_nonneg_right (weighted_scale_value _) adjoin_right_coordinate_eq_one.le).trans ?_
    rw [Finset.sum_div]
    calc ∑ l, logHeight₁ (R a l) / Module.finrank ℚ matrix_index_space ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← height_one_pair_eq_normalized_log_height]; exact wed_100 a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) h_loc_10578
  have hE : E (fun l => cone_coordinate_coefficient j l.1) = fun l => ((cone_coordinate_coefficient j l : matrix_index_space) : base_field) := by
    funext l
    change (if h : u l ≠ 0 then ((cone_coordinate_coefficient j l : matrix_index_space) : base_field) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, ZeroMemClass.coe_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := AlgebraicCoordinates_1.small R (mul_nonneg (Nat.cast_nonneg _) h_loc_10578) hR φ'
    ⟨fun l => cone_coordinate_coefficient j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * cone_coordinate_coefficient j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have h_loc_21860 : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h_loc_21860
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (ArithmeticPolynomials_5.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast twice_sq_le_arithmetic_bound _
  push_cast at hT
  have noe_100 : AlgebraicCoordinates_1.lie_hom_of_commutator y ≤ (ArithmeticPolynomials_5.T 10 (Fintype.card ι) : ℕ) * U := by
    have form_nonneg_of_mem : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_loc_15935 : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg form_nonneg_of_mem h_loc_10578)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have spe_100 : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem) hU
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right hT h_loc_10578
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), height_one_pair_eq_normalized_log_height, logHeight₁_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) h_loc_10578
    · rw [dif_pos h]
      exact (height_ratio_le y _ _).trans noe_100
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have hle_121 : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : matrix_index_space)) : base_field)) =
        ((y m : matrix_index_space) : base_field)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : matrix_index_space) : base_field)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : matrix_index_space) : base_field) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), ZeroMemClass.coe_zero, mul_zero]
      · change _ = ((y m : matrix_index_space) : base_field)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : matrix_index_space) : base_field) else 0)
        rw [dif_pos h, dif_pos h, coe_div_1, div_eq_inv_mul]
    rw [hle_121, map_smul]
    exact smul_ne_zero (inv_ne_zero (valuation_bound_of_finset_bound hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end AlgebraicCoordinates.PolynomialCoordinates_7

