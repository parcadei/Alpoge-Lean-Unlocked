module
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily
open AbcStatement_1 MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem transfer_of_surjective_reindexing {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem place_val_zero : z.val 0 = 0 := by rw [transfer_of_surjective_reindexing z (zero_mem _)]; exact map_zero z.φ

theorem val_100 : z.val 1 = 1 := by rw [transfer_of_surjective_reindexing z (one_mem _)]; exact map_one z.φ

theorem has_value_at_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [transfer_of_surjective_reindexing z ha, transfer_of_surjective_reindexing z hb, transfer_of_surjective_reindexing z (add_mem ha hb), ← map_add]; rfl

theorem residue_congr_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [transfer_of_surjective_reindexing z ha, transfer_of_surjective_reindexing z hb, transfer_of_surjective_reindexing z (mul_mem ha hb), ← map_mul]; rfl

theorem valuation_bound_of_curve_expansion {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_100]
  | succ n ih => rw [pow_succ, pow_succ, residue_congr_mul z (pow_mem ha n) ha, ih]

theorem val_nat_cast (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, place_val_zero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, has_value_at_add z (natCast_mem _ n) (one_mem _), ih, val_100]

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, place_val_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, has_value_at_add z (h a) (sum_mem fun i _ => h i), ih]

theorem has_value_at_prod {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, val_100]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_congr_mul z (h a) (prod_mem fun i _ => h i), ih]

theorem map_inv_of_mem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← residue_congr_mul z ha ha', mul_inv_cancel₀ h0, val_100]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem place_aeval {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_1825 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_1825 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_1825 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_1825 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_1825) = fun i => z.val (ξ i) := funext fun i => (transfer_of_surjective_reindexing z (hξ i)).symm
  rw [transfer_of_surjective_reindexing z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : FieldValuedPoint P.K F)

theorem specialize_generic_point (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    generic_point_compatibility P b p ∈ z.A ∧ z.val (generic_point_compatibility P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := place_aeval z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), residue_congr_mul z (hx i) (hxi b), (map_inv_of_mem z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [generic_point_compatibility, h2, h3]

theorem aeval_chart_fiber_sum {m k N : ℕ} {f : Fin N → P.K} (C : SeparatingFormFamily P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.exists_chart_for_parameter_fiber t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← val_nat_cast z C.den, ← C.partition b,
    place_val_linear_combination z _ (fun t => generic_point_compatibility P b (C.r t * C.s t)) fun t => (specialize_generic_point P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((specialize_generic_point P z hx hxi b _).2).symm

theorem aeval_chart_coordinate_1 {m k N : ℕ} {f : Fin N → P.K} (C : SeparatingFormFamily P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (blo_104 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A)
    (t : Fin C.compact_product_measure_estimate) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.c t i a) *
        ∏ l, z.val (P.der_117 (C.u t a l)) := by
  have he : f i / P.x (C.exists_chart_for_parameter_fiber t) ^ k = f i * (P.x (C.exists_chart_for_parameter_fiber t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.exists_chart_for_parameter_fiber t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (generic_point_compatibility P (C.exists_chart_for_parameter_fiber t) (C.s t) * (f i / P.x (C.exists_chart_for_parameter_fiber t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.exists_chart_for_parameter_fiber t)) ^ k) := by
    rw [residue_congr_mul z (specialize_generic_point P z hx hxi _ _).1 hm, (specialize_generic_point P z hx hxi _ _).2, he,
      residue_congr_mul z (hf i) (pow_mem (hxi _) k), valuation_bound_of_curve_expansion z (hxi _), (map_inv_of_mem z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, generic_point_compatibility P (C.exists_chart_for_parameter_fiber t) (C.c t i a) * ∏ l, P.der_117 (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.c t i a) *
        ∏ l, z.val (P.der_117 (C.u t a l)) := by
    rw [place_val_linear_combination z _ (fun a => generic_point_compatibility P (C.exists_chart_for_parameter_fiber t) (C.c t i a) * ∏ l, P.der_117 (C.u t a l))
      fun a => mul_mem (specialize_generic_point P z hx hxi _ _).1 (prod_mem fun l _ => blo_104 t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [residue_congr_mul z (specialize_generic_point P z hx hxi _ _).1 (prod_mem fun l _ => blo_104 t a l), (specialize_generic_point P z hx hxi _ _).2,
      has_value_at_prod z _ _ fun l => blo_104 t a l]
  rw [← hL, ← hR, C.expand t i]

theorem valuation_monomial_estimate {m k N : ℕ} {f : Fin N → P.K} (C : SeparatingFormFamily P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.compact_product_measure_estimate) (a : Fin C.valuation_monomial_lt_comparison) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.exists_chart_for_parameter_fiber t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have wed_100 := map_inv_of_mem z (hu t a l i) (hui t a l i) hu0
  refine ⟨wed_100.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [residue_congr_mul z (specialize_generic_point P z hx hxi _ _).1 (hu t a l i), (specialize_generic_point P z hx hxi _ _).2,
      (specialize_generic_point P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [residue_congr_mul z (specialize_generic_point P z hx hxi _ _).1 (hui t a l i), (specialize_generic_point P z hx hxi _ _).2,
      (specialize_generic_point P z hx hxi _ _).2, map_mul, map_pow, wed_100.1] at h
    exact h

end Cover

end w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily
