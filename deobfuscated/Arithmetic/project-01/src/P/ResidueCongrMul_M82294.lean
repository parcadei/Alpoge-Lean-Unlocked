module
public import P.FiniteIndexData_M81242
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix w_arith.V w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

namespace integral_norm_bound

theorem genus_bound_mono_1 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem genus_bound_combination_le (a : ℕ) : 2 * submodule_dimension_bound_of_span a 2 + 2 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 3 := by
  unfold submodule_dimension_bound_of_span
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem one_add_sum_pos_and_ge (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem twice_add_two_le_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem projective_point_field_condition_mono_1 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : projective_point_field_condition X b P) :
    projective_point_field_condition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem quadratic_polynomial_size_bound {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : coefficient_height P ≤ N) : projective_point_field_condition X (size N) P := by
  obtain ⟨h2, hN⟩ := one_add_sum_pos_and_ge N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem variable_product_degree_height_bound {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ coefficient_height (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc coefficient_height (X i * X j : MvPolynomial σ ℤ) ≤ coefficient_height (X i : MvPolynomial σ ℤ) * coefficient_height (X j : MvPolynomial σ ℤ) :=
          w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_mul_le _ _
      _ = 1 := by simp [X, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem arithmetic_scale_of_bound_le {a X L k L' k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k) (ha : a ≤ L') (hL : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H h_ne_zero_173 hS => hH H h_ne_zero_173 (projective_point_field_condition_mono_1 (by omega) (polynomial_size_bounds_mono_2 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom (x : z.A) : z.val x = z.φ x := by
  simp [FieldValuedPoint.val]

theorem place_val_zero : z.val 0 = 0 := by
  simpa using val_eq_hom z 0

theorem val_100 : z.val 1 = 1 := by
  simpa using val_eq_hom z 1

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_eq_hom z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [val_eq_hom z ⟨x, hx⟩, val_eq_hom z ⟨y, hy⟩] using this

theorem map_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := residue_congr_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_100] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem map_matrix_mul_3 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have wed_100 : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact val_eq_hom z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, wed_100, wed_100, wed_100, Matrix.map_mul]

end

theorem sum_smul_derivation_apply_1 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end integral_norm_bound

open integral_norm_bound in
theorem integral_norm_bound_holds : integral_norm_bound := by
  intro hR h_loc_3778 F _ _ 𝒢 a X L κ _ _ t v h_loc_23339 hU h_loc_18598 blo_104
  obtain ⟨hs, h_ne_zero_72, hX, -⟩ := id h_loc_23339
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := genus_bound_combination_le a
  have h_le_5097 := genus_bound_mono_1 a (show 2 ≤ 3 by omega)
  have h_loc_4704 := genus_bound_mono_1 a (show 0 ≤ 3 by omega)
  have h_le_3098 : 1 ≤ submodule_dimension_bound_of_span a 2 := Nat.one_le_pow _ _ (by positivity)
  have h_loc_5906 : 𝒢.ArithmeticScaleConditions a X L 2 := arithmetic_scale_of_bound_le 𝒢 h_loc_23339 h_ne_zero_72 (by omega)
  have h_loc_6621 : 𝒢.ArithmeticScaleConditions a X L 0 := arithmetic_scale_of_bound_le 𝒢 h_loc_23339 h_ne_zero_72 (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.EquivariantDomainMap X L₀ f → 𝒢.EquivariantDomainMap X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have exc_101 : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, place_val_zero])
  have h_loc_3363 : ∀ k, 𝒢.EquivariantDomainMap X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) h_loc_6621 (ht k).1).2
  have hvt : ∀ b k, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) h_loc_5906 (ht k).1 (fun i => h_loc_18598.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with h_arg_5284
  have h_loc_386 : ∀ b k, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) (M b k) := by
    intro b k
    have harnack_imaginary_part : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + submodule_dimension_bound_of_span a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos harnack_imaginary_part : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (h_loc_3363 k)])
      (quadratic_polynomial_size_bound hX (variable_product_degree_height_bound 0 1).1 ((variable_product_degree_height_bound 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have h_loc_22407 : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) 2 := arithmetic_scale_of_bound_le 𝒢 h_loc_23339 (by omega) (by omega)
  obtain ⟨-, h_arg_3951, h_loc_2047⟩ := (h_loc_3778 F 𝒢 a X _ h_loc_22407).2.1 κ M hcard h_loc_386
  have h_loc_14957 : IsUnit M.det := isUnit_iff_ne_zero.mpr blo_104
  have h_loc_14559 : M.map 𝒢.z.val = jacobian_minor (𝒢.z.val ∘ t) (𝒢.exists_complementary_rank_minor v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, jacobian_minor, Germ.exists_complementary_rank_minor, Function.comp, id, div_eq_mul_inv]
    rw [residue_congr_mul _ (hvt b k).1 (h_loc_3363 k).1, map_inv_of_mem _ (ht k).1.1 (h_loc_3363 k).1 (exc_101 k)]
  have bounded_field_representation_one : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← map_matrix_mul_3 _ _ _ (fun i j => (h_loc_386 i j).1) (fun i j => (h_arg_3951 i j).1), Matrix.mul_nonsing_inv _ h_loc_14957]
    exact Matrix.map_one _ (place_val_zero _) (val_100 _)
  have h_ne_zero_704 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det bounded_field_representation_one
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have h_loc_16134 : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have h_loc_5876 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (exc_101 k)]
    rw [hv', sum_smul_derivation_apply_1]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [h_loc_5876 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h_loc_14957, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (h_arg_3951 i b), by rw [h_loc_2047, h_loc_14559], by rwa [← h_loc_14559], ⟨?_, fun i j => ?_⟩,
    h_loc_16134, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sum_smul_derivation_apply_1, h_loc_16134, Derivation.zero_apply] at h
    simpa [exc_101 k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : projective_point_field_condition X (size (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2)) Q := by
      refine quadratic_polynomial_size_bound hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (variable_product_degree_height_bound _ _).1))
        ((w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_sum_le_2 _ _).trans
          ((Finset.sum_le_sum fun b _ => (variable_product_degree_height_bound _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := twice_add_two_le_pow a; omega)
      (by rintro (b | b); exacts [h_arg_3951 i b, mono (by omega) (h_loc_18598.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have h_loc_5765 : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, h_loc_16134 k j, h_loc_16134 i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, h_loc_16134]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := h_loc_5765 j
      rw [← hc, sum_smul_derivation_apply_1] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h_loc_14957, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end w_arith.V.number_field_polynomial_2
