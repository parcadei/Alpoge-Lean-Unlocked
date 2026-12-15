module
import P.ResidueCongrMul_M48751
public import P.DerivationFrameCondition_M45383

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.algebraicity_of_everywhere_regular_form
open Matrix w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open Fintype (card)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)

theorem sum_smul_derivation_apply {A : Type} [Field A] [CharZero A] {ι : Type} [Fintype ι]
    (c : ι → A)
    (d : ι → Derivation ℚ A A) (x : A) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := A) (M := A))
    (fun i => c i • d i) Finset.univ) x
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] using h

def valuation_data_of_nat_units {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ)
    (log_height_nat_cast_le_finrank_mul : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) : ValuationUnitChart O n where
  H := {x | x ≠ 0}
  ch := fun _ => 0
  ne_zero := fun h => h rfl
  unit := fun y hy => ⟨fun h => by simp [show y = 0 from h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ hy h => hy (by simp [h, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := log_height_nat_cast_le_finrank_mul

theorem germ_lifting_condition {F : Type} [Field F] (𝒢 : Germ F) {b r N : ℕ} {γ ι : Type}
    {y : γ → 𝒢.K} {t : Fin r → 𝒢.K} {ξ : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K}
    {f : Fin N → 𝒢.K} (h_exists_135 : 𝒢.coordinate_derivation_condition_1 b y t ξ v f) (hξ : ∀ l, ξ l ≠ 0)
    (hlift : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure) (D : Derivation ℚ 𝒢.K 𝒢.K) (I' : Fin r → ι)
    (W : Fin r → ι → 𝒢.K) (hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (I' k)) / ξ (I' k) * W k l)
    (O : ValuationSubring (AlgebraicClosure 𝒢.K))
    (log_height_nat_cast_le_finrank_mul : ∀ j : ℕ, 0 < j → j ≤ b → O.valuation (j : AlgebraicClosure 𝒢.K) = 1)
    (hf : ∀ m, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (D (f m) / f m) ∈ O)
    (h_mem_566 : ∀ k l, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (W k l) ∈ O) (l : ι) :
    algebraMap 𝒢.K (AlgebraicClosure 𝒢.K)
      (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) ∈ O := by
  classical
  set φ := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hφ
  obtain ⟨D', hD'⟩ := hlift 𝒢.K D
  choose v' hv' using fun i => hlift 𝒢.K (v i)
  simp only [← hφ] at hD' hv'
  by_contra hg
  set g := φ (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) with h_arg_11927
  have hg0 : g ≠ 0 := fun h => hg (h ▸ O.zero_mem)
  have hπ : O.valuation g⁻¹ < 1 := by
    have h1 : ¬ O.valuation g ≤ 1 := fun h => hg ((O.valuation_le_one_iff g).mp h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)
  have com_102 : ∀ x : 𝒢.K, φ x ∈ O → O.valuation (g⁻¹ * φ x) < 1 := fun x hx => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hπ ((O.valuation_le_one_iff _).mpr hx)
  obtain ⟨c, hc⟩ := h_exists_135 v' (fun i x => hv' i x) O (valuation_data_of_nat_units O b log_height_nat_cast_le_finrank_mul) (g⁻¹ • D')
    (fun P _ => eq_or_ne _ _) (fun m => by
      by_cases h0 : f m = 0
      · left; simp [h0]
      · right
        refine ⟨(map_ne_zero φ).mpr h0, ?_⟩
        have e : (g⁻¹ • D') (φ (f m)) / φ (f m) - (valuation_data_of_nat_units O b log_height_nat_cast_le_finrank_mul).ch (φ (f m)) =
            g⁻¹ * φ (D (f m) / f m) := by
          simp [valuation_data_of_nat_units, hD', map_div₀, mul_div_assoc]
        rw [e]
        exact com_102 _ (hf m))
  set e : ι → AlgebraicClosure 𝒢.K := fun l' =>
    g⁻¹ * φ (D (ξ l') / ξ l') + ∑ i, c i * φ (v i (ξ l') / ξ l') with h_arg_11472
  have he : ∀ l', O.valuation (e l') < 1 := fun l' => by
    rcases hc l' with h | ⟨_, h⟩
    · exact absurd ((map_eq_zero φ).mp h) (hξ l')
    · convert h using 2
      simp only [h_arg_11472, valuation_data_of_nat_units, sub_zero, ← hφ, Derivation.add_apply, Derivation.smul_apply,
        sum_smul_derivation_apply, smul_eq_mul, hD', hv', map_div₀, add_div,
        Finset.sum_div, mul_div_assoc]
  have key : g⁻¹ * g = e l - ∑ k, e (I' k) * φ (W k l) := by
    have h_loc_6150 : ∀ i, φ (v i (ξ l) / ξ l) = ∑ k, φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l) :=
      fun i => by rw [hW i l]; simp [map_sum, map_mul]
    simp only [h_arg_11927, h_arg_11472, map_sub, map_sum, map_mul, h_loc_6150, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i => c i * φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l))]
    simp only [mul_assoc]
    ring
  have h1 : O.valuation (g⁻¹ * g) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (he l) ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (he _) ((O.valuation_le_one_iff _).mpr (h_mem_566 k l))
  rw [inv_mul_cancel₀ hg0, map_one] at h1
  exact lt_irrefl _ h1

theorem valuation_subring_transfer {K : Type} [Field K] [CharZero K] {μ : Type}
    (y : μ → K) (h : K)
    (H : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ q : ℚ, (q : AlgebraicClosure K) ∈ O) →
      (∀ m, algebraMap K (AlgebraicClosure K) (y m) ∈ O) →
        algebraMap K (AlgebraicClosure K) h ∈ O) :
    IsIntegral (Algebra.adjoin ℚ (Set.range y)) h := by
  set R := Algebra.adjoin ℚ (Set.range y)
  let φ : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  let s : Set (AlgebraicClosure K) :=
    Set.range (fun m => algebraMap K (AlgebraicClosure K) (y m)) ∪
      Set.range (fun q : ℚ => (q : AlgebraicClosure K))
  have h1 : algebraMap K (AlgebraicClosure K) h ∈
      (integralClosure (Subring.closure s) (AlgebraicClosure K)).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    apply H V.1
    · intro q; exact V.2 (Or.inr ⟨q, rfl⟩)
    · intro m; exact V.2 (Or.inl ⟨m, rfl⟩)
  have h2 : IsIntegral (Subring.closure s) (algebraMap K (AlgebraicClosure K) h) := h1
  have hle : Subring.closure s ≤ (R.map φ).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨m, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨y m, Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩
    · have := (R.map φ).algebraMap_mem q
      simpa using this
  let e := Subalgebra.equivMapOfInjective R φ hφ
  let g : Subring.closure s →+* R :=
    { toFun := fun x => e.symm ⟨x.1, hle x.2⟩
      map_one' := by
        rw [← map_one e.symm]; rfl
      map_mul' := fun x x' => by
        rw [← map_mul e.symm]; rfl
      map_zero' := by
        rw [← map_zero e.symm]; rfl
      map_add' := fun x x' => by
        rw [← map_add e.symm]; rfl }
  have hg : ∀ x : Subring.closure s, φ (g x : K) = x := by
    intro x
    calc φ (g x : K) = ((e (g x) : R.map φ) : AlgebraicClosure K) := rfl
      _ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)
  obtain ⟨p, hp, he⟩ := h2
  refine ⟨p.map g, hp.map g, ?_⟩
  apply hφ
  rw [map_zero, Polynomial.eval₂_map]
  have key : (φ : K →+* AlgebraicClosure K).comp ((algebraMap R K).comp g) =
      algebraMap (Subring.closure s) (AlgebraicClosure K) := by
    ext x; exact hg x
  have := Polynomial.hom_eval₂ p ((algebraMap R K).comp g) (φ : K →+* AlgebraicClosure K) h
  rw [key] at this
  rw [show φ (Polynomial.eval₂ ((algebraMap R K).comp g) h p) =
    (φ : K →+* AlgebraicClosure K) (Polynomial.eval₂ ((algebraMap R K).comp g) h p) from rfl, this]
  exact he

theorem compatible_matrix_estimate {F β ι μ κ : Type} [Field F] [Fintype β] [DecidableEq β] [Fintype κ]
    [DecidableEq κ] (indexed_field_element : μ → F) (h_arg_7524 : ι → F) (reduction_coefficient : Matrix β μ F) (h_arg_4362 : Matrix β ι F)
    (matrix_pair_compatible_1 : Matrix κ ι F) (If : β → μ) (h_arg_8508 : κ → ι) (hu : (jacobian_minor indexed_field_element reduction_coefficient If).det ≠ 0) (C : β → F)
    (l : ι) :
    ((-((fun k => (C ᵥ* h_arg_4362) (h_arg_8508 k) / h_arg_7524 (h_arg_8508 k)) ᵥ* (jacobian_minor h_arg_7524 matrix_pair_compatible_1 h_arg_8508)⁻¹)) ᵥ* matrix_pair_compatible_1 + C ᵥ* h_arg_4362) l /
        h_arg_7524 l =
      ∑ a, (C ᵥ* reduction_coefficient) (If a) / indexed_field_element (If a) * (((jacobian_minor indexed_field_element reduction_coefficient If)⁻¹ * h_arg_4362) a l / h_arg_7524 l -
        ∑ k, ((jacobian_minor indexed_field_element reduction_coefficient If)⁻¹ * h_arg_4362) a (h_arg_8508 k) / h_arg_7524 (h_arg_8508 k) *
          (((jacobian_minor h_arg_7524 matrix_pair_compatible_1 h_arg_8508)⁻¹ * matrix_pair_compatible_1) k l / h_arg_7524 l)) := by
  set filtered_power_submodule := jacobian_minor indexed_field_element reduction_coefficient If
  set orbit_approximation := jacobian_minor h_arg_7524 matrix_pair_compatible_1 h_arg_8508
  set c : β → F := fun a => (C ᵥ* reduction_coefficient) (If a) / indexed_field_element (If a) with h_arg_12545
  have hc : C ᵥ* filtered_power_submodule = c := by
    ext a
    simp only [filtered_power_submodule, c, jacobian_minor, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_div,
      mul_div_assoc]
  have hC : C = c ᵥ* filtered_power_submodule⁻¹ := by
    rw [← hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.vecMul_one]
  have h_loc_4365 : C ᵥ* h_arg_4362 = c ᵥ* (filtered_power_submodule⁻¹ * h_arg_4362) := by rw [← Matrix.vecMul_vecMul, ← hC]
  change _ = ∑ a, c a * _
  rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, h_loc_4365]
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.vecMul, dotProduct]
  rw [neg_add_eq_sub, sub_div, Finset.sum_div, Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring


theorem val_aeval_div {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)
    (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) {g x : K} (hg : g ∈ z.A) (hx : x ∈ z.A)
    (hx0 : z.val x ≠ 0) : g / x ∈ z.A ∧ z.val (g / x) = z.val g / z.val x := by
  have hxi : x⁻¹ ∈ z.A := hz x hx hx0
  have hx' : x ≠ 0 := fun h => hx0 (by rw [h]; exact place_val_zero z)
  have hinv : z.val x⁻¹ = (z.val x)⁻¹ := by
    have h1 := residue_congr_mul z hx hxi
    rw [mul_inv_cancel₀ hx', val_100] at h1
    exact (inv_eq_of_mul_eq_one_right h1.symm).symm
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem hg hxi, by rw [residue_congr_mul z hg hxi, hinv, div_eq_mul_inv]⟩

theorem germ_derivation_coordinate_condition {F : Type} [Field F] (𝒢 : Germ F) {κ ι : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (x : ι → 𝒢.K) (I : κ → ι)
    (hx : ∀ l, x l ∈ 𝒢.z.A ∧ 𝒢.z.val (x l) ≠ 0) (hvx : ∀ a l, v a (x l) ∈ 𝒢.z.A)
    (h : (jacobian_minor (𝒢.z.val ∘ x) (𝒢.exists_complementary_rank_minor v x) I).det ≠ 0) : der_108 v (x ∘ I) ≠ 0 := by
  intro h0
  have hd := det_mem_and_map_1 𝒢.z (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i)
    (fun a i => (val_aeval_div 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).1)
  have hm : (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i).map 𝒢.z.val =
      jacobian_minor (𝒢.z.val ∘ x) (𝒢.exists_complementary_rank_minor v x) I := by
    ext a i
    simp only [Matrix.map_apply, Matrix.of_apply, Function.comp_apply, jacobian_minor, Germ.exists_complementary_rank_minor]
    exact (val_aeval_div 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).2
  apply h
  rw [← hm, ← hd.2]
  unfold der_108 at h0
  rw [h0, place_val_zero]

theorem arithmetic_scale_derivation_bound {F : Type} [Field F] [CharZero F] (𝒢 : Germ F)
    (h_loc_3778 : polynomial_family_hypothesis_2) {a X L r : ℕ} (h_le_2285 : 𝒢.ArithmeticScaleConditions a X L 2) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (ξ : ι → 𝒢.K) (I : Fin r → ι)
    (hreg : ∀ i l, 𝒢.EquivariantDomainMap X L (v i (ξ l))) (h_loc_2086 : der_108 v (ξ ∘ I) ≠ 0) :
    LinearIndependent F (𝒢.exists_complementary_rank_minor v ξ).row := by
  classical
  set M : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) with hM
  have h_linIndep_42 : LinearIndependent 𝒢.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have wed_100 : g ᵥ* (Matrix.of fun a i => v a ((ξ ∘ I) i) / (ξ ∘ I) i) = 0 := by
      ext j
      have := congrFun hg (I j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, hM, Matrix.of_apply,
        Pi.zero_apply] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply,
        ← mul_div_assoc, ← Finset.sum_div, this, zero_div]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h_loc_2086 wed_100)
  have h1 := (h_loc_3778 F 𝒢 a X L h_le_2285).1 (Fin r) ι M hι fun i j => hreg i j
  have h2 : M.map 𝒢.z.val = 𝒢.exists_complementary_rank_minor v ξ := by ext i l; rfl
  rw [h2, h_linIndep_42.rank_matrix, Matrix.rank_eq_finrank_span_row] at h1
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank]; exact h1.symm)


theorem sq_le_valuation_exponent_bound (r a : ℕ) : a * a ≤ valuation_exponent_bound r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : 2 * (Nat.log 2 a + 1) ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    Nat.mul_le_mul ((by norm_num : 2 ≤ 32).trans (Nat.le_self_pow (by omega) 32)) (by omega)
  calc a * a ≤ 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 a + 1) := Nat.mul_le_mul h1.le h1.le
    _ = 2 ^ (2 * (Nat.log 2 a + 1)) := by rw [← pow_add]; ring_nf
    _ ≤ valuation_exponent_bound r a := Nat.pow_le_pow_right (by norm_num) h2

theorem four_le_valuation_exponent (r a : ℕ) : 4 ≤ valuation_exponent_bound r a := by
  have h2 : 2 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 2 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ valuation_exponent_bound r a     := Nat.pow_le_pow_right (by norm_num) h2

theorem le_valuation_exponent_bound (r a : ℕ) : a ≤ valuation_exponent_bound r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : Nat.log 2 a + 1 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := by
    have : 1 ≤ 32 ^ (r + 2) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)

theorem valuation_exponent_le_of_sq_le {r a a' : ℕ} (ha' : valuation_exponent_bound r a ^ 2 ≤ a') :
    valuation_exponent_bound r a ≤ a' := by
  have := four_le_valuation_exponent r a
  nlinarith

theorem one_le_of_exponent_bound_sq_le {r a a' : ℕ} (ha' : valuation_exponent_bound r a ^ 2 ≤ a') : 1 ≤ a' := by
  have := four_le_valuation_exponent r a
  have := valuation_exponent_le_of_sq_le ha'
  omega

theorem add_rank_mul_le_exponent_bound {a a' r N n : ℕ} (hN : N ≤ 2 * valuation_exponent_bound r a)
    (hn : n ≤ a) (hr : r ≤ a) (ha' : valuation_exponent_bound r a ^ 2 ≤ a') : N + r * n ≤ a' := by
  have h1 := sq_le_valuation_exponent_bound r a
  have h2 := four_le_valuation_exponent r a
  have h3 : r * n ≤ a * a := Nat.mul_le_mul hr hn
  have h4 : 3 * valuation_exponent_bound r a ≤ valuation_exponent_bound r a ^ 2 := by nlinarith
  omega

theorem genus_bound_sum_le_1 (a' L r : ℕ) (hr : r ≤ a') :
    L + submodule_dimension_bound_of_span a' 1 + submodule_dimension_bound_of_span a' 3 + submodule_dimension_bound_of_span a' 2 + (r + 6) * submodule_dimension_bound_of_span a' 1 + submodule_dimension_bound_of_span a' 4 + 1 ≤
      L + submodule_dimension_bound_of_span a' 6 := by
  simp only [submodule_dimension_bound_of_span, pow_one]
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1000 ≤ c := by omega
  have hrc : r + 6 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have e1 : c ≤ c ^ 5 := by
    calc c = c ^ 1 := (pow_one c).symm
      _ ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e2 : c ^ 2 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have spe_100 : c ^ 3 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have finite_prime_condition_of_max_valuation_diff : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e0 : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ hc0
  have eval_append_rename_right : (r + 6) * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c hrc
  have eval_zero_combination_eq_sq : 6 * c ^ 5 ≤ c ^ 6 := by
    rw [pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem twice_size_le_size_succ (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h := two_le_twice_floor_exp_add_one L
  have e : size (L + 1) = size L * size L := by
    unfold size
    rw [pow_succ, pow_mul, sq]
  rw [e]
  exact Nat.mul_le_mul_right _ h

theorem le_pow_size_of_le {n X L : ℕ} (hX : 2 ≤ X) (h : n ≤ L) : n ≤ X ^ size L :=
  calc n ≤ L := h
    _ ≤ size L := one_add_sum_pos_and_ge L
    _ ≤ 2 ^ size L := Nat.lt_two_pow_self.le
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _


theorem interpolation_of_dual_coordinates {K : Type} [Field K] [CharZero K] {r : ℕ} {ι : Type}
    (v : Fin r → Derivation ℚ K K) (P : Matrix (Fin r) (Fin r) K) (ξ : ι → K) (I : Fin r → ι)
    (hξ : ∀ l, ξ l ≠ 0)
    (h_loc_16134 : ∀ i k, (∑ b, P i b • v b) (ξ (I k)) = if i = k then ξ (I k) else 0) (i : Fin r)
    (l : ι) :
    v i (ξ l) / ξ l = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
  set G : Matrix (Fin r) (Fin r) K := Matrix.of fun i k => v i (ξ (I k)) / ξ (I k) with hG
  have hPG : P * G = 1 := by
    ext i k
    have h := h_loc_16134 i k
    rw [sum_smul_derivation_apply] at h
    simp only [Matrix.mul_apply, hG, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hξ]
  have h_loc_7162 : G * P = 1 := mul_eq_one_comm.mp hPG
  have e : ∀ b, ∑ k, G i k * P k b = if i = b then 1 else 0 := fun b => by
    have h := congrFun (congrFun h_loc_7162 i) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc v i (ξ l) / ξ l = ∑ b, (∑ k, G i k * P k b) * (v b (ξ l) / ξ l) := by
        simp [e]
    _ = ∑ k, ∑ b, G i k * P k b * (v b (ξ l) / ξ l) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_smul_derivation_apply, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hG, Matrix.of_apply]
        ring

theorem valuation_sum_le_one {F : Type} [Field F] {κ : Type}
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (s : Finset κ) (x : κ → F)
    (hx : ∀ i ∈ s, w (x i) ≤ 1) : w (∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (max_le (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)))


theorem projective_point_of_domain_maps {F : Type} [Field F] (𝒢 : Germ F) {a X : ℕ}
    (exists_mvpolynomial_of_bivariate : ∀ L : ℕ, ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a →
      a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → projective_point_field_condition X (size L) P →
        𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (MvPolynomial.aeval y P))
    (hs : 𝒢.s ≤ a) (ha : 0 < a) (hX : 2 ≤ X) {κ : Type} (g : κ → 𝒢.K) (t : Finset κ) :
    ∀ L : ℕ, a ≤ L → (∀ k ∈ t, 𝒢.EquivariantDomainMap X L (g k)) →
      𝒢.EquivariantDomainMap X (L + (t.card + 1) * submodule_dimension_bound_of_span a 1) (∑ k ∈ t, g k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro L h_ne_zero_72 _
    have h := exists_mvpolynomial_of_bivariate L (Fin 0) Fin.elim0 (MvPolynomial.C 0) hs h_ne_zero_72 hX (by simp)
      (fun l => l.elim0) (projective_condition_int_constant (size_pos_1 L) 0 (by simp))
    simpa using h
  | insert i t hi ih =>
    intro L h_ne_zero_72 hg
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := ih L h_ne_zero_72 fun k hk => hg k (Finset.mem_insert_of_mem hk)
    have h2 : 𝒢.EquivariantDomainMap X (L + (t.card + 1) * submodule_dimension_bound_of_span a 1) (g i) :=
      𝒢.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (hg i (Finset.mem_insert_self i t))
    have h3 := equivariant_domain_closed_under_addition 𝒢 (exists_mvpolynomial_of_bivariate _) hs ha (by omega) hX h2 h1
    rw [show L + (t.card + 1 + 1) * submodule_dimension_bound_of_span a 1 = L + (t.card + 1) * submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 1 by ring]
    exact h3


end w_arith.V.number_field_polynomial_2.algebraicity_of_everywhere_regular_form
