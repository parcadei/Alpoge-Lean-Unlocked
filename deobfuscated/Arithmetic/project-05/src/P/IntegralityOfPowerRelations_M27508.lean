module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace local_dedekind_condition

def eval_binary_polynomial {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : BinaryPolynomial_1[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma map_aeval_aeval_2 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : BinaryPolynomial_1) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma binary_eval_eq_eval_two {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : BinaryPolynomial_1) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma binary_aeval_identity (p : BinaryPolynomial_1) : aevalAeval (R := ℚ) (C X : BinaryPolynomial_1) X p = p := by
  have : aevalAeval (R := ℚ) (C X : BinaryPolynomial_1) X = AlgHom.id ℚ BinaryPolynomial_1 :=
    (aevalAevalEquiv ℚ BinaryPolynomial_1).symm.injective (by simp)
  exact congr($this p)

lemma map_eval_binary_polynomial {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : BinaryPolynomial_1[X]) : φ (eval_binary_polynomial t u w s) = eval_binary_polynomial (φ t) (φ u) (φ w) s := by
  unfold eval_binary_polynomial
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => map_aeval_aeval_2 φ.toRatAlgHom t u p

lemma binary_eval_mem_valuation_ring {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : BinaryPolynomial_1) : aevalAeval x y p ∈ S := by
  have := map_aeval_aeval_2 S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma eval_binary_polynomial_mem {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : BinaryPolynomial_1[X]) : eval_binary_polynomial t u w s ∈ S := by
  have := map_eval_binary_polynomial S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (eval_binary_polynomial (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def transform_nested_polynomial_1 (c : BinaryPolynomial_1) (s : BinaryPolynomial_1[X]) : BinaryPolynomial_1[X] := C c - C X * X * s

lemma eval_transform_nested_polynomial {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : BinaryPolynomial_1) (s : BinaryPolynomial_1[X]) :
    eval_binary_polynomial t u w (transform_nested_polynomial_1 c s) = aevalAeval t u c - u * w * eval_binary_polynomial t u w s := by
  simp [eval_binary_polynomial, transform_nested_polynomial_1]

lemma specialize_binary_relation (f A : BinaryPolynomial_1) (δ : BinaryPolynomial_1[X]) (hA : A ≠ 0)
    (hrel : eval_binary_polynomial (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    eval_binary_polynomial (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : BinaryPolynomial_1 := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have h_loc_17229 : IsUnit (algebraMap BinaryPolynomial_1 E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hm0 |>.isUnit
  have h_loc_11665 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let h_loc_12919 : R →+* E := IsLocalization.Away.lift m h_loc_17229
  let h_loc_12855 : R →+* Ω := IsLocalization.Away.lift m h_loc_11665
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap BinaryPolynomial_1 R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, h_loc_12919 (algebraMap BinaryPolynomial_1 R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have h_mem_2487 : ∀ p, h_loc_12855 (algebraMap BinaryPolynomial_1 R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have h_loc_13458 : h_loc_12919 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have h_loc_10172 : h_loc_12855 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_mem_2487, ← map_mul, hκ, map_one]
  set r := eval_binary_polynomial (algebraMap BinaryPolynomial_1 R f) (algebraMap BinaryPolynomial_1 R A * κ)
    (algebraMap BinaryPolynomial_1 R (derivative f) * κ) δ
  have h_loc_3535 : h_loc_12919 r = 0 := by
    rw [map_eval_binary_polynomial]
    simpa only [map_mul, hE, h_loc_13458] using hrel
  have h_loc_9263 : h_loc_12855 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(h_loc_12919 $hp)
    rw [map_mul, h_loc_3535, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mp h1.symm
    have h2 := congr(h_loc_12855 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, h_mem_2487] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ h_loc_11665.ne_zero)
  rw [map_eval_binary_polynomial] at h_loc_9263
  simpa only [map_mul, h_mem_2487, h_loc_10172, m, aevalAeval_X] using h_loc_9263

lemma valuation_rat_eq_one {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have eva_108 : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr eva_108)).mp h2)

lemma monic_sub_const_nat_degree {f : BinaryPolynomial_1} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem binary_derivative_eval_identity (f A c : BinaryPolynomial_1) (s : BinaryPolynomial_1[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        eval_binary_polynomial (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : packing_polynomial_relation_1 (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, h_loc_19712⟩ := monic_sub_const_nat_degree hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, h_loc_19712] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ h_loc_13692 scaled_root_bound
  have period_pairing_add_left_1 : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at scaled_root_bound
    exact scaled_root_bound
  have orbit_height : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, scaled_root_bound, zero_mul, sub_zero]
  have has_deriv_at_radial_eval : derivative (f - C (C a)) = derivative f := by simp
  rw [orbit_height, has_deriv_at_radial_eval]
  set α := aevalAeval x ρ A with h_loc_7181
  set d := aevalAeval x ρ (derivative f) with h_arg_3825
  have hx0 : x ≠ 0 := fun h => h_loc_13692 (h ▸ O.zero_mem)
  by_cases has_matrix_derivative_at_ratio : d = 0
  · simp [has_matrix_derivative_at_ratio]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have h_loc_12117 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hA
  have h_loc_14221 : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr (by simp)
  have h_mem_2124 : eval_binary_polynomial (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (transform_nested_polynomial_1 c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at h_loc_12117 h_loc_14221 ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, eval_transform_nested_polynomial, hrel, sub_self]
  have exists_ad_nilpotent_eigenvector_of_row_pairings := specialize_binary_relation f A (transform_nested_polynomial_1 c s) hA h_mem_2124 x ρ hx0 hα0
  have spe_100 : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have finite_prime_condition_of_max_valuation_diff : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← h_loc_7181, ← h_arg_3825, spe_100, finite_prime_condition_of_max_valuation_diff, period_pairing_add_left_1, eval_transform_nested_polynomial, sub_eq_zero] at exists_ad_nilpotent_eigenvector_of_row_pairings
  set W := x * α / d
  set v := O.valuation
  let boundary_order_submodule : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => h_loc_13692 ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ boundary_order_submodule := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (eval_binary_polynomial (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (eval_binary_polynomial_mem boundary_order_submodule (boundary_order_submodule.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * eval_binary_polynomial (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, valuation_rat_eq_one O hQ ha]
    rw [valuation_rat_eq_one O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (binary_eval_mem_valuation_ring boundary_order_submodule (boundary_order_submodule.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at hL
  exact (hR.trans_eq hL.symm).false

def specialization_subring (t u w : E) : Subring E where
  carrier := {e | ∃ c : BinaryPolynomial_1, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomial_1[X], e * aevalAeval t u c = eval_binary_polynomial t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, eval_binary_polynomial, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [eval_binary_polynomial]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, eval_binary_polynomial, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [eval_binary_polynomial]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [eval_binary_polynomial, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma binary_eval_mem_1 (t u w : E) (s : BinaryPolynomial_1[X]) : eval_binary_polynomial t u w s ∈ specialization_subring t u w :=
  ⟨1, by simp, s, by simp⟩

lemma inv_aeval_aeval_mem (t u w : E) {c : BinaryPolynomial_1} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ specialization_subring t u w :=
  ⟨c, hc, 1, by rw [eval_binary_polynomial, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma adjoin_singleton_le_binary_field (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ specialization_subring t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ specialization_subring t u w := by
    simpa [eval_binary_polynomial] using binary_eval_mem_1 t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have tan_101 : (C q : BinaryPolynomial_1).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := inv_aeval_aeval_mem t u w tan_101 (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma map_positive_trace_ratio (g : BinaryPolynomial_1) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := map_aeval_aeval_2 (algebraMap BinaryPolynomial_1 E).toRatAlgHom (C X) X g
  rw [binary_aeval_identity] at this
  exact this

lemma algebraic_over_monic_evaluation (f A : BinaryPolynomial_1) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have h_loc_6324 : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, h_loc_6324⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← binary_eval_eq_eval_two, ← map_positive_trace_ratio]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : BinaryPolynomial_1, IsIntegral D (ι g) := fun g => by
    rw [map_positive_trace_ratio]
    exact binary_eval_mem_valuation_ring ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma integrality_of_power_relations (f A : BinaryPolynomial_1) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ specialization_subring (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let witt_lift_binary_variable_weight : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [eval_binary_polynomial] using binary_eval_mem_1 t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ witt_lift_binary_variable_weight := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ witt_lift_binary_variable_weight := hB _ (by simpa [eval_binary_polynomial] using binary_eval_mem_1 t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have h_loc_3782 : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact binary_eval_mem_valuation_ring witt_lift_binary_variable_weight htV hxV g
  obtain ⟨r, hr0, hint⟩ := (algebraic_over_monic_evaluation f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring h_loc_3782
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have h_ne_zero_640 : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have h_loc_8684 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_loc_8684 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, binary_eval_eq_eval_two, binary_eval_eq_eval_two, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => h_loc_8684 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := binary_eval_mem_1 t x₁⁻¹ w (C (reflect N g))
    simp only [eval_binary_polynomial, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (inv_aeval_aeval_mem t x₁⁻¹ w hc0 hc))
    have eva_108 : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr eva_108)).mp h2)
  have h_loc_306 : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, h_loc_306, one_mul] at h_ne_zero_640
  exact (V.valuation_le_one_iff _).mp h_ne_zero_640

theorem exists_relation_of_general_position (f A : BinaryPolynomial_1) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : binary_pairing_relation f A) : ∃ c : BinaryPolynomial_1, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomial_1[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        eval_binary_polynomial (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := specialization_subring t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr (by simp)
  have h_loc_12117 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [eval_binary_polynomial] using binary_eval_mem_1 t u w (C X)
  have hwB : w ∈ B := by simpa [eval_binary_polynomial] using binary_eval_mem_1 t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have lie_bracket_eq_zero_of_ne : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [lie_bracket_eq_zero_of_ne, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * eval_binary_polynomial t u w s := by rw [hs]
  obtain ⟨V, h_loc_16392, h_loc_6260⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => h_loc_16392 he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (h_loc_6260 ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : dominant_after_coordinate_inversion f V := by
      refine ⟨fun c hc => hB c (adjoin_singleton_le_binary_field t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (integrality_of_power_relations f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end local_dedekind_condition

theorem specialise_1 : local_dedekind_condition := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', h_loc_19712⟩ := local_dedekind_condition.monic_sub_const_nat_degree hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, h_loc_19712]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := local_dedekind_condition.exists_relation_of_general_position f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun scaled_root_bound => ha (local_dedekind_condition.binary_derivative_eval_identity f A c s hf hd hA hrel a scaled_root_bound)

end w_arith.Deduction_1.RationalValues_1
