module
public import P.MemMapRangeIffCoeffMem_M21162

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open Corollaries_1.NumberFieldResidueField
open scoped MatrixGroups ModularForm

theorem number_field_ideal_relation : number_field_global_condition_1 := by
  classical
  intro hMod hInt h_exists_5 h_loc_18205 formHeight_1 h_arg_12601 h_loc_8282 h_loc_5310 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ h_loc_21236 hlead hj hx hy h_loc_23654 hlo_148 hxw hyw house_zero_2
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have first_period_eq : M ≠ 0 := by positivity
  obtain ⟨L, v, wed_100, h_loc_8339, h_le_2484, hint, com_102⟩ := h_arg_12601 F φ w M (Nat.one_le_iff_ne_zero.mpr first_period_eq)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have h_loc_16963 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M first_period_eq
  have h_mem_2302 : ζ ∈ L := h_le_2484 ζ h_loc_16963.pow_eq_one
  set h_loc_844 : L := ⟨ζ, h_mem_2302⟩
  have h_loc_2881 : IsPrimitiveRoot h_loc_844 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp h_loc_16963
  have h_loc_6882 : v h_loc_844 = 1 := abs_root_of_unity_1 v first_period_eq h_loc_2881.pow_eq_one
  have h_ne_zero_359 : h_loc_844 ≠ 0 := h_loc_2881.ne_zero first_period_eq
  have hvp : v (p : L) = 1 := (com_102 (p : F) (p : L) (by simp)).2 hlo_148
  have h_loc_5876 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have h_loc_16132 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h_loc_24224 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply h_le_2484
    rw [hM, pow_succ', pow_mul, h_loc_16132, one_pow]
  have h_loc_13105 : ∀ b : prime_complex_subring p, (b : ℂ) ∈ L := by
    have hle : prime_complex_subring p ≤ L.toSubring := by
      unfold prime_complex_subring
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_loc_24224)
    exact fun b => hle b.2
  have h_loc_9998 : ∀ b : prime_complex_subring p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [h_loc_16132]; exact isIntegral_one)
    have hle : prime_complex_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold prime_complex_subring
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := nonarchimedean_unit_ball v wed_100 with hB
  have h_le_339 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have h_loc_12292 : ∀ b : prime_complex_subring p, (⟨b, h_loc_13105 b⟩ : L) ∈ B := fun b => hint _ (h_loc_9998 b)
  have h_loc_10565 : ∀ i : ℕ, h_loc_844 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, h_loc_6882, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := h_loc_5310 p L v wed_100 h_loc_13105 hint
  have h_loc_447 : χ (p : prime_complex_subring p) ≠ 0 := by
    intro h
    rw [hχ (p : prime_complex_subring p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose complex_of_rooted_direction_system hc1 nor_101 hc3 hlo_110 using fun γ : SL(2, ZMod p) => h_loc_18205 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let extension_set_of_finset : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * complex_of_rooted_direction_system γ m z, h_loc_13105 ⟨_, nor_101 γ m z⟩⟩
  have extension_size_le : ∀ γ m z, ((extension_set_of_finset γ m z : L) : ℂ) = complex_of_rooted_direction_system γ m z := by
    intro γ m z
    simp only [extension_set_of_finset]
    push_cast
    field_simp
  have h_mem_356 : ∀ γ m z, extension_set_of_finset γ m z ∈ B := fun γ m z => B.mul_mem (h_le_339 6) (h_loc_12292 ⟨_, nor_101 γ m z⟩)
  let h_loc_182 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have h_loc_10503 : ∀ i : h_loc_182, ∃ z, v (extension_set_of_finset i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * complex_of_rooted_direction_system i.1 t z, nor_101 i.1 t z⟩) h_loc_447
      (fun z => by
        change (p : ℂ) ^ 6 * complex_of_rooted_direction_system i.1 t z = _
        rw [hlo_110 i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * complex_of_rooted_direction_system i.1 t z, h_loc_13105 ⟨_, nor_101 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (h_loc_9998 ⟨_, nor_101 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [extension_set_of_finset, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have h_le_7853 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have h_le_5071 : Fintype.card h_loc_182 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans h_le_7853)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := h_loc_8282 L v h_loc_182 (Fin 3 → ZMod p) (fun i z => extension_set_of_finset i.1 t z) M h_loc_844 wed_100 h_loc_2881 h_loc_5876
    h_le_5071 (fun i z => h_mem_356 i.1 t z) h_loc_10503
  let h_loc_8576 : SL(2, ZMod p) → L := fun γ => ∑ z, h_loc_844 ^ e z * extension_set_of_finset γ t z
  have h_mem_2260 : ∀ γ, h_loc_8576 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (h_loc_10565 _) (h_mem_356 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, h_loc_9582, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have even_theta_relations_of_arithmetic_data : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have h_le_1404 : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let shifted_weierstrass_value : L := ⟨φ x, h_loc_8339 x⟩
  let minimal_polynomial_matrix_identity : L := ⟨φ j, h_loc_8339 j⟩
  have h_loc_9170 : 1 < v minimal_polynomial_matrix_identity := (com_102 j minimal_polynomial_matrix_identity rfl).1 h_loc_23654
  have h_ne_zero_760 : minimal_polynomial_matrix_identity ≠ 0 := fun h => by rw [h, map_zero] at h_loc_9170; linarith
  have hvx : v shifted_weierstrass_value < 1 := by
    by_cases hx0 : x = 0
    · have : shifted_weierstrass_value = 0 := by ext; simp [shifted_weierstrass_value, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (com_102 x⁻¹ shifted_weierstrass_value⁻¹ (by simp [shifted_weierstrass_value])).1 hinv
      have h_ne_zero_1180 : shifted_weierstrass_value ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos h_ne_zero_1180)).mp h1
  let witt_pullback : L := shifted_weierstrass_value / minimal_polynomial_matrix_identity ^ (p - 1)
  have hvs : v witt_pullback < 1 := by
    have h1 : 1 ≤ v minimal_polynomial_matrix_identity ^ (p - 1) := one_le_pow₀ h_loc_9170.le
    calc v witt_pullback = v shifted_weierstrass_value / v minimal_polynomial_matrix_identity ^ (p - 1) := by simp [witt_pullback, map_div₀, map_pow]
      _ ≤ v shifted_weierstrass_value := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have h_mem_1997 : witt_pullback ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have h_mem_202 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [h_le_339 12, B.zero_mem])
      (by split_ifs; exacts [h_le_339 12, B.zero_mem])
  have h_loc_2000 : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have h_loc_9509 : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ hlo_156
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h_le_214 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have eva_108 := h_loc_2000 γ
    obtain ⟨h1, h2⟩ := opposite_eigenvectors_not_both_vertical (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (eva_108 a ha)
      (eva_108 b hb) (h_le_214 a c haJ) (h_le_214 b (-c) h_loc_21236)
    rcases h2 hlo_156 with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let h_loc_3250 : SL(2, ZMod p) → Fin 2 → L := fun γ => ![h_loc_8576 γ ^ (12 * p), constL γ - witt_pullback]
  have h_le_2576 : ∀ γ i, v (h_loc_3250 γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (h_mem_2260 γ) _
    · exact B.sub_mem (h_mem_202 γ) h_mem_1997
  have h_exists_46 : ∀ γ, ∃ i, v (h_loc_3250 γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (h_loc_8576 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - witt_pullback) = 1
      have h_loc_16709 : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [h_loc_9509 γ (not_not.mp hg), abs_sub_eq_of_lt v wed_100 (by rw [h_loc_16709]; exact hvs), h_loc_16709]
  have h_le_1152 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ h_le_7853
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := h_loc_8282 L v SL(2, ZMod p) (Fin 2) h_loc_3250 M h_loc_844 wed_100 h_loc_2881 h_loc_5876 h_le_1152 h_le_2576 h_exists_46
  let h_loc_22331 : L := h_loc_844 ^ f2 1 * (h_loc_844 ^ f2 0)⁻¹
  have h_mem_1168 : h_loc_22331 ∈ B := B.mul_mem (h_loc_10565 _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, h_loc_6882, one_pow, inv_one])
  have homogeneous_pred : ∀ γ, v (h_loc_8576 γ ^ (12 * p) + h_loc_22331 * (constL γ - witt_pullback)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : h_loc_8576 γ ^ (12 * p) + h_loc_22331 * (constL γ - witt_pullback) =
        (h_loc_844 ^ f2 0)⁻¹ * (h_loc_844 ^ f2 0 * h_loc_3250 γ 0 + h_loc_844 ^ f2 1 * h_loc_3250 γ 1) := by
      simp only [h_loc_3250, h_loc_22331, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, h_loc_6882, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, tensor_action_1 ρ (h * red γ) (torsion_coordinate_value κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * complex_of_rooted_direction_system (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h_loc_6759 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, torsion_coordinate_value κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        tensor_action_1 ρ (red δ) (torsion_coordinate_value κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← tensor_action_mul_right]
    simp only [hθ]
    rw [tensor_action_mul_2]
    simp [red, map_mul, mul_assoc]
  have h_loc_18186 : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, h_loc_97⟩ := formHeight_1 p (k : ℤ) f c' hp1.le hsum h_loc_6759 h_loc_18186
  obtain ⟨lie_generators_eq_smul, h_mem_382, h_arg_13726, h_arg_9538, h_arg_11942⟩ := h_exists_5 p (by omega)
  obtain ⟨P, prime_characteristic_coefficients, h_loc_2047, h_loc_17346, h_loc_24562⟩ := discriminant_eisenstein_expansion formHeight_1 p r (3 * m') hp1.le
  obtain ⟨Q, auxiliary_index_type, h_loc_8246, h_lt_1177, h_loc_19629⟩ :=
    discriminant_eisenstein_expansion formHeight_1 p r (3 * (p - 1) + 3 * m') hp1.le
  have h_loc_25173 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have h_loc_13771 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have h_loc_15938 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases h_loc_25173 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_loc_1294 : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases h_loc_25173 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_inj_58 : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [h_loc_15938]; push_cast; ring
  have h_le_3994 : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [h_loc_1294]; push_cast; ring
  set lam : ℂ := (h_loc_22331 : ℂ) with h_arg_12279
  set period_series_value : ℂ := (witt_pullback : ℂ) with h_arg_7784
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast h_loc_13771.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast h_inj_58.symm (P.mul (lie_generators_eq_smul a + lie_generators_eq_smul b)) +
      (-(lam * period_series_value)) • ModularForm.mcast h_le_3994.symm Q
  have h_loc_7746 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(lie_generators_eq_smul a) + ⇑(lie_generators_eq_smul b))) +
      (-(lam * period_series_value)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have h_loc_9450 : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(lie_generators_eq_smul (a ᵥ* (red γ).1)) + ⇑(lie_generators_eq_smul (b ᵥ* (red γ).1)))) +
        (-(lam * period_series_value)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [h_loc_13771]
      exact slash_pow _ _ _ _
    have h2 : (⇑P * (⇑(lie_generators_eq_smul a) + ⇑(lie_generators_eq_smul b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(lie_generators_eq_smul (a ᵥ* (red γ).1)) + ⇑(lie_generators_eq_smul (b ᵥ* (red γ).1))) := by
      rw [h_inj_58, ModularForm.mul_slash_SL2, SlashAction.add_slash, h_arg_13726 a γ ha, h_arg_13726 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [h_le_3994]
    rw [h_loc_7746, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(lie_generators_eq_smul u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (lie_generators_eq_smul u) (by exact_mod_cast hp0) (by simp)
  have h_mem_2074 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * prime_characteristic_coefficients) *
          (qExpansion p ⇑(lie_generators_eq_smul (a ᵥ* (red γ).1)) + qExpansion p ⇑(lie_generators_eq_smul (b ᵥ* (red γ).1)))) +
        (-(lam * period_series_value)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * auxiliary_index_type) := by
    intro γ
    obtain ⟨h_le_2568, h_lt_377⟩ := h_loc_97 γ
    obtain ⟨hPa, h_loc_3991⟩ := h_loc_24562 γ
    obtain ⟨hQa, hQq⟩ := h_loc_19629 γ
    have ten_101 := q_expansion_pow_succ p _ h_le_2568 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at ten_101
    have h_loc_17364 := analytic_at_cusp_add (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have h_ne_zero_828 := analytic_at_cusp_mul hPa h_loc_17364
    rw [h_loc_9450, qExpansion_add (analytic_at_cusp_add ten_101.1
        (analytic_cusp_smul _ h_ne_zero_828)) (analytic_cusp_smul _ hQa),
      qExpansion_add ten_101.1 (analytic_cusp_smul _ h_ne_zero_828), qExpansion_smul h_ne_zero_828,
      qExpansion_smul hQa, qExpansion_mul hPa h_loc_17364, qExpansion_add (hper _) (hper _), ten_101.2, h_lt_377,
      h_loc_3991, hQq]
  let R : Subring ℂ := B.map L.subtype
  have h_loc_8440 : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (mem_map_range_iff_coeff_mem R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have h_le_73 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (mem_map_range_iff_coeff_mem R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have h_loc_272 : ∀ γ m, c' γ m = ((∑ z, h_loc_844 ^ e z * extension_set_of_finset (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', extension_size_le]
    rfl
  have h_mem_1540 : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [h_loc_272]
    exact h_loc_8440 _ (B.sum_mem fun z _ => B.mul_mem (h_loc_10565 _) (h_mem_356 _ _ _))
  have h_loc_15886 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(lie_generators_eq_smul u)).coeff i ∈ R := by
    intro u i hu
    have h := h_loc_8440 (((p : L) ^ 12)⁻¹ * ⟨_, h_loc_13105 ⟨_, h_arg_9538 u i hu⟩⟩)
      (B.mul_mem (h_le_339 12) (h_loc_12292 ⟨_, h_arg_9538 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have h_loc_22361 : lam ∈ R := h_loc_8440 _ h_mem_1168
  have h_lt_54 : period_series_value ∈ R := h_loc_8440 _ h_mem_1997
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [h_mem_2074 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((mem_map_range_iff_coeff_mem R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact h_mem_1540 γ m) _)
      (Subring.mul_mem _ (hSC _ h_loc_22361) (Subring.mul_mem _ (h_le_73 _) (Subring.add_mem _
        ((mem_map_range_iff_coeff_mem R _).mpr fun m => h_loc_15886 _ m (h_loc_2000 _ a ha))
        ((mem_map_range_iff_coeff_mem R _).mpr fun m => h_loc_15886 _ m (h_loc_2000 _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem h_loc_22361 h_lt_54))) (h_le_73 _)
  have h_loc_16179 : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, h_loc_5603⟩ := Subring.mem_map.mp ((mem_map_range_iff_coeff_mem R _).mp (hmem γ) i)
    exact ⟨u, h_loc_5603.symm, hu⟩
  have h_lt_1273 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [even_theta_relations_of_arithmetic_data, hrq]; ring
  have h_loc_2173 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((h_loc_8576 (red γ) ^ (12 * p) + h_loc_22331 * (constL (red γ) - witt_pullback) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨abv_100, hei_109⟩ := leading_coeff_pow_series (c' γ) t (12 * p) (h_lt_1273 γ)
    rw [hidx] at abv_100 hei_109
    have h_loc_12963 : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(lie_generators_eq_smul (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(lie_generators_eq_smul (b ᵥ* (red γ).1))).coeff 0 := by
      rw [h_arg_11942 _ (h_loc_2000 _ a ha), h_arg_11942 _ (h_loc_2000 _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have h_loc_15837 : prime_characteristic_coefficients.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_loc_17346]
    have h_loc_18187 : auxiliary_index_type.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_lt_1177]
    have h_loc_8320 : c' γ t = ((h_loc_8576 (red γ) : L) : ℂ) := h_loc_272 γ t
    rw [h_mem_2074 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, abv_100,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_map_mul, PowerSeries.coeff_map, map_add, h_loc_15837, h_loc_18187, ← h_loc_12963,
        h_loc_8320]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [h_arg_12279, h_arg_7784]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hei_109 i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have h_loc_3829 : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, homogeneous_pred (red γ), (h_loc_2173 γ).1, (h_loc_2173 γ).2⟩
  have hθ : torsion_coordinate_value κ s τ =
      (fun y : Fin 3 → ZMod p => period_coordinate_value κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun house_zero_2 z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, tensor_action_1 ρ (h * red 1) (torsion_coordinate_value κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, tensor_action_mul_right]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have h_ne_zero_746 : φ j ≠ 0 := fun h => h_ne_zero_760 (by ext; simp [minimal_polynomial_matrix_identity, h])
  have hlo_102 : period_series_value * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : period_series_value = φ x / φ j ^ (p - 1) := by simp [period_series_value, witt_pullback, shifted_weierstrass_value, minimal_polynomial_matrix_identity]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have h_loc_15893 : Φ τ = 0 := by
    have h := congrFun h_loc_7746 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, h_loc_2047, h_loc_8246, h_mem_382 a τ ha, h_mem_382 b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * hlo_102 +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have h_loc_1179 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h_loc_1179
    exact (inv_ne_zero hΔ) h_loc_1179.symm
  have hjc : (minimal_polynomial_matrix_identity : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [h_loc_1179, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [h_loc_1179, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ minimal_polynomial_matrix_identity 1 hp1.le wed_100 hμ0 hjc hDL h_loc_16179).2
    (by rw [AbsoluteValue.map_one]; exact h_loc_9170) h_loc_3829 h_loc_15893

end Corollaries_1
